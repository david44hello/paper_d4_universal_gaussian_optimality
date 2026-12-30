#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# From a clean checkout with Elan, Bash, Python 3.11+ and GNU coreutils,
# run ./scripts/check.sh in lean/. Lake obtains the pinned dependencies.
# The last line of a successful comparison is "Your solution is okay!".
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
sha256sum --check FROZEN_STATEMENTS_SHA256SUMS
python3 scripts/audit.py --scan
challenge=$(python3 -c 'import json; print(json.load(open("comparator.json"))["challenge_module"])')
solution=$(python3 -c 'import json; print(json.load(open("comparator.json"))["solution_module"])')
lake build Torus "$challenge" "$solution"
python3 scripts/audit.py
mkdir -p .lake
log=$(mktemp .lake/comparator.XXXXXXXX.log)
lake comparator 2>&1 | tee "$log"
grep -q '^Your solution is okay!' "$log"
sha256sum --check --status FROZEN_STATEMENTS_SHA256SUMS
