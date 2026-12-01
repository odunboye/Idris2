#!/usr/bin/env python3
"""Build a fresh isolated RefC runtime and run golden/safepoint tests.

Usage: python3 tests/refc/validate.py [--sanitizer none|address|thread]
Requires an already built fork compiler and base/prelude libraries.
"""
import argparse
import difflib
import os
from pathlib import Path
import shlex
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
DEFAULT = ['casts', 'buffer', 'stringcasts', 'unicode', 'integers', 'bitops',
           'cycleCollect', 'cycle-finalizer', 'ioref-race', 'concurrency', 'threads', 'cycle_stress',
           'ffi-callback', 'ffi-struct']


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sanitizer', choices=['none', 'address', 'thread'], default='none')
    parser.add_argument('--timeout', type=int, default=120)
    parser.add_argument('--repeat', type=int, default=1)
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument('--all', action='store_true', help='run every non-underscore RefC golden test')
    selection.add_argument('--safepoint-only', action='store_true', help='repeat just the standalone protocol harness')
    parser.add_argument('--packed-bits64', action='store_true',
                        help='build the runtime and generated code with the packed Bits64 ABI')
    parser.add_argument('--instrument-dependencies', action='store_true',
                        help='also rebuild support/c and C fixtures with validation flags')
    parser.add_argument('tests', nargs='*', default=DEFAULT)
    args = parser.parse_args()
    if args.repeat < 1 or args.timeout < 1:
        parser.error('repeat and timeout must be positive')
    compiler = ROOT / 'build/exec/idris2'
    runtime = ROOT / 'support/refc'
    tests = ROOT / 'tests/refc'
    if args.all:
        args.tests = sorted(p.name for p in tests.iterdir()
                            if not p.name.startswith('_') and (p / 'run').is_file())
    if args.safepoint_only:
        args.tests = []
    env = os.environ.copy()
    # Ambient cross-build/feature switches must not contaminate native validation.
    for key in list(env):
        if key.startswith('IDRIS2_NO_') or key.startswith('IDRIS2_CROSS_'):
            del env[key]
    env.pop('IDRIS2_SYSROOT', None)
    # testutils.sh relocates installed package/data paths when a prefix is
    # supplied. Match make testenv's metadata even in standalone containers.
    env['NAME_VERSION'] = Path(subprocess.check_output(
        [str(compiler), '--libdir'], env=env, text=True).strip()).name
    env['TEST_IDRIS2_DATA'] = str(ROOT / 'support')
    paths = [str(ROOT / 'libs' / lib / 'build/ttc') for lib in ('base', 'prelude', 'network', 'contrib', 'linear')]
    env['IDRIS2_PATH'] = os.pathsep.join(paths)
    cc = shlex.split(env.get('CC', 'cc'))
    flags = ['-O1', '-g', '-fno-omit-frame-pointer', '-I' + str(runtime)]
    if args.packed_bits64:
        flags += ['-DIDRIS2_REFC_PACKED_BITS64']
    cc_version = subprocess.check_output(cc + ['--version'], text=True)
    if 'Free Software Foundation' in cc_version:
        # Huge generated functions exceed GCC's debug-variable tracking limit.
        # Keep line/stack debug info and all sanitizer checks, without that
        # optional tracking pass emitting informational stderr into goldens.
        flags += ['-fno-var-tracking-assignments']
    brew = subprocess.run(['sh', '-c', 'command -v brew >/dev/null && brew --prefix'],
                          capture_output=True, text=True)
    link = []
    if brew.returncode == 0:
        prefix = brew.stdout.strip()
        flags += ['-I' + prefix + '/include']
        link += ['-L' + prefix + '/lib']
    if args.sanitizer != 'none':
        flags += ['-fsanitize=' + ('address,undefined' if args.sanitizer == 'address' else 'thread')]
    if args.sanitizer == 'address':
        env['ASAN_OPTIONS'] = 'halt_on_error=1'
        if sys.platform.startswith('linux'):
            # A caller's ambient options must not silently disable leak checks.
            env['ASAN_OPTIONS'] += ':detect_leaks=1'
            env['LSAN_OPTIONS'] = 'exitcode=23'
    env['UBSAN_OPTIONS'] = 'halt_on_error=1:print_stacktrace=1'
    env['TSAN_OPTIONS'] = 'halt_on_error=1'
    failures = []
    with tempfile.TemporaryDirectory(prefix='refc-validation-') as tmp:
        out = Path(tmp)
        def run(command, **kwargs):
            return subprocess.run(command, env=env, timeout=args.timeout, check=True, **kwargs)
        print('Compiler:', subprocess.check_output([str(compiler), '--version'], text=True).strip(), flush=True)
        print('Runtime: fresh sources; sanitizer:', args.sanitizer, flush=True)
        def build_runtime(destination, extra_flags=()):
            destination.mkdir(exist_ok=True)
            objects = []
            for source in sorted(runtime.glob('*.c')):
                if source.name.startswith('bench_'):
                    continue
                obj = destination / (source.stem + '.o')
                run(cc + flags + list(extra_flags) + ['-c', str(source), '-o', str(obj)])
                objects.append(str(obj))
            run(['ar', 'rcs', str(destination / 'libidris2_refc.a')] + objects)
        build_runtime(out)
        if 'no-gmp' in args.tests:
            build_runtime(out / 'no-gmp', ['-DIDRIS2_NO_GMP'])
        # Explicit directives avoid relying on an installed/stale runtime archive.
        wrapper = out / 'idris2'
        support = ROOT / 'support/c/libidris2_support.a'
        if args.instrument_dependencies:
            support_dir = out / 'support'
            support_dir.mkdir()
            objects = []
            for source in sorted((ROOT / 'support/c').glob('*.c')):
                obj = support_dir / (source.stem + '.o')
                run(cc + flags + ['-fPIC', '-c', str(source), '-o', str(obj)])
                objects.append(str(obj))
            support = support_dir / 'libidris2_support.a'
            run(['ar', 'rcs', str(support)] + objects)
        wrapper.write_text('#!/bin/sh\nexec ' + shlex.quote(str(compiler)) +
                           ' --directive "refc-lib-dir=${REFC_VALIDATION_RUNTIME}"' +
                           ' --directive ' + shlex.quote('support-lib=' + str(support)) + ' "$@"\n')
        wrapper.chmod(0o755)
        env['IDRIS2_REFC_LIB_DIR'] = str(out)
        env['REFC_VALIDATION_RUNTIME'] = str(out)
        env['IDRIS2_REFC_SUPPORT_LIB'] = str(support)
        # The backend prepends its installed header path. Put source headers
        # first at the actual C compiler boundary to prevent mixed-ABI builds.
        cc_wrapper = out / 'cc'
        cc_wrapper.write_text('#!/bin/sh\nexec ' + shlex.join(cc + flags) + ' "$@"\n')
        cc_wrapper.chmod(0o755)
        env['IDRIS2_CC'] = str(cc_wrapper)
        if args.instrument_dependencies or args.packed_bits64:
            env['CC'] = str(cc_wrapper)
        # Never reuse a fixture left instrumented by a previous gate mode.
        env['MAKEFLAGS'] = env.get('MAKEFLAGS', '') + ' -B'
        # Inject validation flags at the compiler boundary, not through Idris
        # overrides that would mask CFLAGS/LDFLAGS deliberately set by tests.
        for key in ('IDRIS2_CFLAGS', 'IDRIS2_CPPFLAGS', 'IDRIS2_LDFLAGS', 'IDRIS2_LDLIBS'):
            env.pop(key, None)
        env['LDFLAGS'] = shlex.join(link)
        probe = out / 'safepoint'
        run(cc + flags + [str(tests / '_safepoint/test_safepoint.c'),
                         str(runtime / 'safepoint.c'), str(runtime / 'refc_util.c'),
                         '-pthread', '-o', str(probe)])
        for iteration in range(args.repeat):
            started = time.monotonic()
            with subprocess.Popen([str(probe)], env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, text=True,
                                  start_new_session=True) as process:
                timed_out = False
                try:
                    stdout, stderr = process.communicate(timeout=args.timeout)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    # Keep the timeout a failure, but preserve protocol progress
                    # and Linux wait states before killing the process group.
                    for task in Path('/proc', str(process.pid), 'task').glob('*'):
                        try:
                            print('safepoint wait:', task.name,
                                  (task / 'wchan').read_text().strip(), flush=True)
                        except OSError:
                            pass
                    # Two time-separated progress snapshots distinguish a
                    # slow probe from a fixed phase. The deadline still fails.
                    for _ in range(2):
                        try:
                            process.send_signal(signal.SIGUSR1)
                        except ProcessLookupError:
                            pass
                        try:
                            stdout, stderr = process.communicate(timeout=0.2)
                            break
                        except subprocess.TimeoutExpired:
                            continue
                    else:
                        try:
                            os.killpg(process.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                        stdout, stderr = process.communicate()
                print(stdout, end='', flush=True)
                print(stderr, end='', file=sys.stderr, flush=True)
                print(f'Safepoint elapsed: {time.monotonic() - started:.2f}s', flush=True)
                if timed_out or process.returncode:
                    failures.append('safepoint')
                    print('FAIL safepoint:', 'TIMEOUT' if timed_out else process.returncode,
                          flush=True)
            for name in args.tests:
                # Feature flags change Integer layout: use a matching archive,
                # not a GMP runtime with merely -lgmp removed from the link.
                selected_runtime = out / 'no-gmp' if name == 'no-gmp' else out
                env['REFC_VALIDATION_RUNTIME'] = str(selected_runtime)
                env['IDRIS2_REFC_LIB_DIR'] = str(selected_runtime)
                directory = tests / name
                if directory.parent != tests or not (directory / 'run').is_file():
                    parser.error('unknown test: ' + name)
                try:
                    with subprocess.Popen(['sh', './run', str(wrapper)], cwd=directory,
                                          env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                          text=True, start_new_session=True) as process:
                        try:
                            stdout, stderr = process.communicate(timeout=args.timeout)
                        except subprocess.TimeoutExpired:
                            os.killpg(process.pid, signal.SIGKILL)
                            process.communicate()
                            raise
                        result = subprocess.CompletedProcess(process.args, process.returncode,
                                                             stdout, stderr)
                    expected = (directory / 'expected').read_text()
                    passed = result.returncode == 0 and result.stdout == expected and not result.stderr
                    print(f'{name} [{iteration + 1}]: {"PASS" if passed else "FAIL"}', flush=True)
                    if not passed:
                        failures.append(name)
                        print(''.join(difflib.unified_diff(expected.splitlines(True),
                                                         result.stdout.splitlines(True),
                                                         fromfile='expected', tofile='actual')))
                        print(result.stderr)
                except subprocess.TimeoutExpired:
                    failures.append(name)
                    print(name + ': TIMEOUT', flush=True)
    return int(bool(failures))


if __name__ == '__main__':
    sys.exit(main())
