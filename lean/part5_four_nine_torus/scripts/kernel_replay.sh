#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Run ./scripts/kernel_replay.sh in lean/ for both native replays, the
# whole-library export checks and a bounded paranoid comparison. Set NANODA_BIN
# to a separate NanoDa executable to include it on the same library export.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
export LEAN_ABORT_ON_PANIC=1
sha256sum --check FROZEN_STATEMENTS_SHA256SUMS
python3 scripts/audit.py --scan
solution=$(python3 -c 'import json; print(json.load(open("comparator.json"))["solution_module"])')
lake build Torus "$solution"
bin=$(lean --print-prefix)/bin
export PATH="$bin:$PATH"
for checker in leanchecker leanchecker-paranoid; do
    for root in Torus "$solution"; do
        echo "$checker $root"
        LEAN_NUM_THREADS=1 lake env "$bin/$checker" "$root"
    done
done
ulimit -S -s 65536
python3 scripts/replay.py "$bin" "$solution"
log=$(mktemp .lake/paranoid.XXXXXXXX.log)
# Request the extra kernels explicitly. Letting each use every available
# processor would run several large integer certificates concurrently.
config=$(mktemp .lake/kernels.XXXXXXXX.json)
python3 - "$bin" "$config" <<'PY'
import json
from pathlib import Path
import sys

toolchain = Path(sys.argv[1])
env = ["env", f"PATH={toolchain}:/usr/bin:/bin"]
config = json.loads(Path("comparator.json").read_bytes())
config["external_kernels"] = {
    "leanchecker-paranoid": [*env, "leanchecker-paranoid", "--from-export"],
    "lean4lean": [*env, "lean4lean", "--import"],
    "nanoda": ["nanoda_bin"],
    "con-leche": ["con-leche", "--jobs=1"],
    "con-ron": ["con-ron", "--jobs=1"],
}
Path(sys.argv[2]).write_text(json.dumps(config), encoding="utf-8")
PY
lake comparator --config="$config" 2>&1 | tee "$log"
grep -q '^Your solution is okay!' "$log"
sha256sum --check --status FROZEN_STATEMENTS_SHA256SUMS
