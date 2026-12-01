#!/bin/sh

set -e # exit on any error

if [ "$OS" = windows ] || [ "$OS" = Windows_NT ]; then
    BOOTSTRAP_PREFIX=$(cygpath -m "$PWD")/bootstrap-build
else
    BOOTSTRAP_PREFIX=$PWD/bootstrap-build
fi

IDRIS2_CG="${IDRIS2_CG-"chez"}"

echo "bootstrapping in: $BOOTSTRAP_PREFIX"
export LD_LIBRARY_PATH="${LD_LIBRARY_PATH:-"${BOOTSTRAP_PREFIX}/lib"}"
export DYLD_LIBRARY_PATH="${DYLD_LIBRARY_PATH:-"${BOOTSTRAP_PREFIX}/lib"}"
export IDRIS2_DATA="${IDRIS2_DATA:-"${BOOTSTRAP_PREFIX}/support"}"

# The checked-in seed predates irrelevant Pi binders in Data.Squash.
# The compiler itself does not import this module. Restore the full manifest
# before building the libraries with the new compiler.
base_package=libs/base/base.ipkg
base_manifest=
if grep -q '^[[:space:]]*Data\.Squash,[[:space:]]*$' "$base_package"; then
    base_manifest=$(mktemp)
    cp "$base_package" "$base_manifest"
    restore_base_manifest() {
        cp "$base_manifest" "$base_package"
        rm -f "$base_manifest"
    }
    trap restore_base_manifest EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    sed '/^[[:space:]]*Data\.Squash,[[:space:]]*$/d' "$base_manifest" >"$base_package"
fi

$MAKE bootstrap-libs IDRIS2_CG="$IDRIS2_CG" \
    PREFIX="$BOOTSTRAP_PREFIX" SCHEME="$SCHEME"
$MAKE bootstrap-install IDRIS2_CG="$IDRIS2_CG" \
    PREFIX="$BOOTSTRAP_PREFIX" SCHEME="$SCHEME"

if [ -n "${base_manifest:-}" ]; then
    restore_base_manifest
    trap - EXIT INT TERM
fi

# Now rebuild everything properly
$MAKE clean-libs IDRIS2_BOOT="$BOOTSTRAP_PREFIX/bin/idris2"
# CI may request only the libraries relevant to its backend gate. Default
# bootstrapping still builds everything, including the papers library.
set -f
# Split the whitespace-separated make target list without expanding globs.
# shellcheck disable=SC2086
$MAKE ${IDRIS2_BOOTSTRAP_TARGETS:-all} IDRIS2_BOOT="$BOOTSTRAP_PREFIX/bin/idris2" IDRIS2_CG="$IDRIS2_CG" \
    SCHEME="$SCHEME"
echo 'bootstrap stage 2 complete'
