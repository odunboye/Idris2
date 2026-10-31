# C-related upstream port

Reviewed upstream c35a6bd16c against the previous 214eb4547 snapshot.
This is a selective C-support port, not a merge of all upstream compiler changes.

- #3797 (6dcf1593be): add Data.Buffer.emptyBuffer; test its zero size.
- #3873 (89ba32eb5e): add missing signed buffer bindings and expanded buffer
  regression coverage. Use this fork's setBufferInt8/getBufferInt8 helpers
  instead of upstream's unsigned/Int64 byte helpers, matching the Int8 ABI.
- #3832 (0781ad1766): import string-cast regression tests, but DO NOT rename
  runtime symbols. This fork's cPrimType StringType is already "String" and
  agrees with its idris2_cast_String_to_* runtime functions. Upstream uses
  "string" and therefore needs a different spelling. Preserve Unicode handling;
  narrow numeric parser semantics were repaired separately during validation.
- #3880 (7f0189f64f): remove redundant Windows _environ declaration. Actual
  Windows compilation still needs validation on Windows.

Validation: base library rebuild succeeded. RefC buffer (including emptyBuffer),
stringcasts, unicode and integers golden tests passed using local base/prelude
TTC directories and the fork's runtime archive. Subsequent fresh-runtime
validation reproduced and fixed nine narrow string-cast mismatches: modular
semantics now replace clamping for 8/16/32-bit casts. This is a separate local
correctness fix, not an upstream change. Subsequent local fixes address struct
argument ownership, cycle collection, finalization and machine-arithmetic UB;
all 47 current fixtures now pass the full gates on macOS and Linux arm64. See VALIDATION.md for findings, fixes and remaining release
validation work.

Example environment from the fork root:

    export IDRIS2_PATH="$PWD/libs/base/build/ttc:$PWD/libs/prelude/build/ttc"
    export IDRIS2_REFC_LIB_DIR="$PWD/support/refc"
    export IDRIS2_REFC_SUPPORT_LIB="$PWD/support/c/libidris2_support.a"

IDRIS2_PATH entries omit the TTC version: the compiler appends it.
