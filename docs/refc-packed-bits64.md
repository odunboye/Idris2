# Packed Bits64 for RefC

The opt-in packed profile stores unsigned values up to `2^62 - 1` in a
tagged machine word on 64-bit targets. Larger values keep their full width in
a heap box. On 32-bit targets the profile uses the boxed representation.

The compiler also selects an inline list node when it can prove that a
constructor's head is a `Bits64`. The node stores all 64 bits directly, even
when the value would need a heap box on its own. Ordinary list pattern
matching can read both node layouts, so a list can pass through polymorphic
Idris code without a layout conversion. A consumer materializes a separate
`Bits64` value only when it uses the head.

A matching tail-recursive builder can also keep its two `Bits64` state
arguments as C scalars. The worker transfers the list accumulator into a
new cons after computing a supported scalar update. In the packed profile,
the constructor writes the full-width head directly into the node. The
default profile uses conventional boxed heads with the same worker.

A first-order, tail-recursive consumer can also keep its `Bits64`
accumulator in a C scalar and read the head directly. RefC selects that
worker when the empty case returns the accumulator and the nonempty case
computes a supported scalar update before recursing on the unchanged tail.
The worker reads either list layout, and its boxed entry point remains
compatible with ordinary RefC calls. The polymorphic Prelude `sum` still
uses its generic fold.

RefC can fuse an arithmetic-progression builder over an empty list with
an immediate, single-use scalar fold. The fold can start from a boxed
argument or a `Bits64` literal such as `0`. The fused loop traverses values in
the same order as the prepended list, including when arithmetic wraps.
There are no intermediate list nodes. A list that escapes or has another
consumer follows the ordinary path.

An exclusive inline node can transfer its tail and release the node under
the cycle collector's existing synchronization. A shared node still
releases its reference through the general path.

Build the separate archive from the repository root.

```sh
make -C support/refc build-packed-bits64
```

Use the archive with the matching flag when compiling an Idris program.

```sh
export IDRIS2_CPPFLAGS="-DIDRIS2_REFC_PACKED_BITS64"
idris2 --cg refc --directive "refc-lib-dir=$PWD/support/refc/build/packed-bits64" \
  -o app Main.idr
```

Rebuild every object that exchanges RefC values, including generated C,
incremental build objects, and C FFI shims, with the same flag. The native C
FFI representation of an unboxed `uint64_t` argument remains unchanged.
RefC FFI code that handles `Value *` should use `idris2_vp_to_Bits64` and
`idris2_mkBits64`. The packed archive uses a distinct constructor symbol
that catches many mismatched builds at link time. Rebuild objects from the
previous tag-only packed profile to use inline list nodes. C code that handles
lists of unknown representation must use the list head accessor rather than
reading the first constructor slot as a pointer. For a nonempty list, use
`idris2_listHead(node, 1)` followed by `idris2_retainListHead(node, head)`
while you still own a reference to the node. The resulting owned head can
outlive the node and must be released with `idris2_removeReference`. The
tail remains a conventional constructor edge.

Use the regression runner to build and test a matching runtime and generated
objects.

```sh
python3 tests/refc/validate.py --packed-bits64 --instrument-dependencies --all
```

`bench/BenchRefCInlineList.c` is a separate layout prototype. Its monomorphic
nodes store the full `uint64_t` payload alongside a tail pointer. The
`inline` mode keeps the specialized layout end to end. The `boundary`
mode copies into a generic RefC list so the benchmark includes conversion.

On a hosted build with GMP and libffi available, compile the prototype with
the same profile and compare both modes on the same input.

```sh
cc -O2 -DIDRIS2_REFC_PACKED_BITS64 -Isupport/refc \
  bench/BenchRefCInlineList.c \
  support/refc/build/packed-bits64/libidris2_refc.a \
  support/c/libidris2_support.a -lgmp -lffi -pthread -lm -o bench-inline-list
./bench-inline-list inline 1000000
./bench-inline-list boundary 1000000
```
