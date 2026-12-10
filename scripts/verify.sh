#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
export LEAN_NUM_THREADS="${GATEWAY_CHECK_CPUS:-2}"
lake build
lake build GatewayChecks.Solution
lake env lean -DautoImplicit=false verification/Check.lean
