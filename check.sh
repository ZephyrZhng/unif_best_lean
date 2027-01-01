#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"

# Follow awgn-lean's inventory check so a forgotten import cannot hide a proof.
diff -u <(find UnifBest -name '*.lean' -type f | sed -e 's/\.lean$//' -e 's|/|.|g' -e 's/^/public import /' | sort) \
        <(grep '^public import UnifBest\.' UnifBest.lean | sort)

lake --wfail build UnifBest
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --verbose UnifBest
