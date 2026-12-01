#!/bin/sh
# Bootstrap the fork with its older checked-in seed compiler, then validate the
# complete base library using the newly built compiler. Intended for clean CI.
set -eu
cd "$(dirname "$0")/../.."
# Build the libraries used by the RefC tests.
IDRIS2_BOOTSTRAP_TARGETS='idris2-exec bootstrap-libs contrib test-lib' \
    make bootstrap SCHEME="${SCHEME:-scheme}"
# Package discovery requires compatible TTC metadata, not just IDRIS2_PATH.
# Install only into the isolated bootstrap prefix, never the host user prefix.
make install-libs PREFIX="$PWD/bootstrap-build" SCHEME="${SCHEME:-scheme}"
