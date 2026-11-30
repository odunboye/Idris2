# RefC ownership and collector invariants

## External primitives

ANF ownership is not the same as the runtime function's argument convention.
The codegen table in Compiler/RefC/RefC.idr now distinguishes transferred
arguments from borrowed containers and ignored type/world/proof arguments:

| Primitive | Transferred arguments (zero-based) |
| --- | --- |
| newIORef | 1 (payload) |
| writeIORef | 2 (replacement payload) |
| newArray | 1, 2 (length and initial payload) |
| arraySet | 3 (replacement payload) |
| onCollect | 1, 2 (pointer and finalizer) |
| onCollectAny | 0, 1 |
| getField | 0, 3, 4 |
| setField | 0, 3, 4, 6 |
| readIORef / arrayGet / os / codegen | none |

Borrowed values passed to consuming parameters are retained. Arguments borrowed
or ignored by the runtime are released by the generated caller on their last
owned use, after obtaining the result. Each last-owned reference is released
once even if the same variable occurs multiple times. Keep the codegen table
synchronized with prim.c and struct_support.c.

IORef/array readers hold cc_lock across load+retain. Writers hold the same lock
across exchange, release it, then decref the displaced value. This protects leaf
payloads too, without running arbitrary finalizers while holding the publication
lock. Compound operations such as modifyIORef are NOT thereby made atomic.

## Foreign strings and callback results

Ordinary C/RefC String results remain borrowed: copy before dropping arguments,
never blindly free static strings, getenv data or pointers into argument memory.
Malloc-owned RefC strings opt in explicitly:

    %foreign "RefC:fastPack,owned-string"

The wrapper copies to an Idris string, calls libc free on the raw result, then
releases its inputs. The marker may coexist with normal library/header fields:

    "RefC:idrnet_sockaddr_ipv4,libidris2_support,idris_net.h,owned-string"

Only use this for CFString results allocated with malloc-compatible allocation;
it does not describe arbitrary pointers, custom deallocators, or other backends.
Current annotations cover fastPack, fastConcat, getBufferString, stdin getStr
and IPv4 address formatting. getStr returns the malloc-owned getline buffer;
even an empty line/EOF buffer must be freed after copying. The stdin-owned
regression covers CRLF, empty/Unicode lines and EOF, including LeakSanitizer.
A wrong annotation is a caller/library contract violation.

Libffi callback scalar results are extracted then decref'd. Pointer-bearing
results need a separate lifetime contract; do not apply scalar cleanup to a
backing string or managed pointer. The handwritten string-iterator finalizer
consumes its transferred pointer wrapper, matching generated Idris finalizers.

## Constructor reuse

When a unique constructor shell is reused, extracted used fields transfer to
owned locals. Clear the shell's old slots before releasing unused fields or
running more Idris code. Otherwise collection may traverse moved/freed pointers.
Unused fields must be decref'd, not silently overwritten. Freeing an unused
buffered reuse shell must also remove it from the collector's candidate list.
Ignored arguments of erased constructors likewise need last-owned cleanup.

## Cycle collection and finalization

- Discover all WHITE objects before freeing any. Mark visits to handle shared
  edges and back-edges, but defer reclamation until discovery is complete.
- Integer representation uses reserved bit 7; collector colour/buffering uses
  bits 0..2. Test the integer bit explicitly. Sharing these bits corrupted both
  small-integer and GMP values when a formerly leaked graph was really scanned.
- A batch containing finalizers is restored to normal reference counts, then
  every candidate is pinned. Detach finalizer closures before calling them.
- Resume other mutators during callbacks: a finalizer may fork/join or block.
  Keep the collector election held so another trial-deletion pass cannot run.
- After callbacks, unpin, reacquire the safepoint and rescan. Resurrection must
  preserve the newly reachable graph; finalizers must not run twice.
- Main and worker threads register before heap access. New registrations wait
  out an active safepoint. Collector-local polls must not park the collector.

## ABI and remaining limits

**Rebuild and install runtime headers and archive together.** The small-integer
flag layout changed; stale installed headers/objects can corrupt values. The
validation gate intentionally uses source headers and fresh archives, not the
normal installation. These changes do not certify mixed-version artifacts.

For a `C:` callback the outer foreign wrapper keeps the Idris closure
alive until the C call returns. The trampoline borrows that closure and
takes a separate reference for each invocation. The wrapper frees the
trampoline before dropping its own reference. The descriptor is prepared
once per signature. Callbacks stay on the calling thread and do not
escape the foreign call. A string result transfers a malloc-owned copy
to C. `AnyPtr` returns preserve the pointee's existing ownership. See the
[backend reference](../../docs/source/backends/refc.rst#c-callbacks).

Exceptional foreign exit, retained callbacks, and foreign-thread
callbacks are outside this contract. Recursively traversed graphs can
still consume C stack proportional to their depth. The bounded stress
suite exercises finalization and resurrection, including deep graphs
with a parked worker.
