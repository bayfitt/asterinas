#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# The "all" mode includes the resource-intensive heap-backed manifest proof.
set -euo pipefail
cd -- "$(dirname -- "$0")/../../.."

features=()
case "${1-models}" in
    models) ;;
    all) features=(--features kani-heap-manifest) ;;
    *) echo "Usage: $0 [models|all]" >&2; exit 2 ;;
esac
if (( $# > 1 )); then
    echo "Usage: $0 [models|all]" >&2
    exit 2
fi

# Optimize the exhaustive native comparison, keeping test-profile overflow
# checks and debug assertions. Do not change the profile passed to Kani.
CARGO_PROFILE_TEST_OPT_LEVEL=2 cargo test --locked -p puzzlefs-format "${features[@]}"
args=(-j "${KANI_JOBS:-4}" -p puzzlefs-format --tests --output-format terse "${features[@]}")
help=$(cargo kani --help)
if [[ $help == *--locked* ]]; then
    exec cargo kani --locked "${args[@]}"
fi

# Kani 0.68 lacks --locked. Fail if the lockfile changes during verification.
before=$(cksum < Cargo.lock)
status=0
cargo kani "${args[@]}" || status=$?
if [[ $(cksum < Cargo.lock) != "$before" ]]; then
    echo "Cargo.lock changed during Kani verification" >&2
    exit 1
fi
exit "$status"
