#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
if [[ "$#" -gt 1 ]]; then
    printf "Expected at most one argument\n" >&2
    exit 2
fi
if [[ "${1:-}" == --independent ]]; then
    set -- nanoda
fi
mode=${1:-comparator}
if [[ "$#" -gt 1 || ! "$mode" =~ ^(comparator|nanoda)$ ]]; then
    printf 'Usage: %s [comparator|nanoda]\n' "$0" >&2
    exit 2
fi

# Affinity survives Comparator's environment filtering inside Bubblewrap.
# The thread setting also limits direct Lake invocations.
limit=${GATEWAY_CHECK_CPUS:-2}
affinity=$(python3 - "$limit" <<'PY'
import os
import sys

limit = int(sys.argv[1])
if limit < 1:
    raise SystemExit("GATEWAY_CHECK_CPUS must be positive")
print(",".join(map(str, sorted(os.sched_getaffinity(0))[:limit])))
PY
)
export LEAN_NUM_THREADS="$limit"
run() {
    printf '\n'
    printf '%q ' "$@"
    printf '\n'
    taskset --cpu-list "$affinity" "$@"
}


python3 verification/check.py
config=comparators/comparator.json
if [[ "$mode" == nanoda ]]; then config=comparators/comparator-nanoda.json; fi
run timeout --kill-after=15s "${COMPARATOR_TIMEOUT:-1200s}" lake --no-ansi comparator --config "$config"
