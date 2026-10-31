#!/bin/sh
# Bootstrap the fork with its older checked-in seed compiler, then validate the
# complete base library using the newly built compiler. Intended for clean CI.
set -eu
cd "$(dirname "$0")/../.."
backup=$(mktemp)
cp libs/base/base.ipkg "$backup"
restore() {
    cp "$backup" libs/base/base.ipkg
    rm -f "$backup"
}
trap restore EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

# The seed cannot parse irrelevant Pi binders in Data.Squash. No compiler
# module imports it. Defer just this module until the current compiler exists;
# do not edit its source or report it as successfully bootstrapped by the seed.
python3 - <<'PY'
from pathlib import Path
path = Path('libs/base/base.ipkg')
source = path.read_text()
entry = '          Data.Squash,\n'
if source.count(entry) != 1:
    raise SystemExit('Expected exactly one Data.Squash entry; review bootstrap staging')
path.write_text(source.replace(entry, ''))
PY
# RefC needs prelude/base/network and test dependencies, not libs/papers.
# papers currently has independent typechecking failures in this fork.
IDRIS2_BOOTSTRAP_TARGETS='idris2-exec bootstrap-libs contrib test-lib' \
    make bootstrap SCHEME="${SCHEME:-scheme}"
restore
trap - EXIT
# Include the deferred module in the final library build. Any failure remains
# a real CI failure; never silently ship an incomplete base package.
make base SCHEME="${SCHEME:-scheme}"
# Package discovery requires compatible TTC metadata, not just IDRIS2_PATH.
# Install only into the isolated bootstrap prefix, never the host user prefix.
make install-libs PREFIX="$PWD/bootstrap-build" SCHEME="${SCHEME:-scheme}"
