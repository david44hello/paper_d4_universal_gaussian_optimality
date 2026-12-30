#!/usr/bin/env python3
"""Scan the local sources or check the kernel axiom lists for the four main results."""
# Copyright (C) Dave Goel 2026--now. See LICENSE.
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BANNED = re.compile(r"\b(?:sorry|sorryAx|admit|native_decide|implemented_by|extern|unsafe|"
                    r"debug\.skipKernelTC|csimp|axiom|axioms)\b")
ROW = re.compile(r"^'([^'\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", re.M)


def scan(config):
    challenge = Path(config["challenge_module"].replace(".", "/") + ".lean")
    holes = 0
    # Inspect local files, including the verification programs, but never dependencies.
    for directory, folders, files in os.walk(".", onerror=fail):
        folders[:] = [name for name in folders if name not in {".lake", ".git"}]
        for name in files:
            if not name.endswith(".lean"):
                continue
            path = Path(directory, name)
            for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
                if path == Path("PrintAxioms.lean") and re.fullmatch(r"#print axioms Torus\.\w+", line):
                    continue
                for hit in BANNED.findall(line):
                    if hit == "sorry" and path == challenge:
                        holes += 1
                    else:
                        raise SystemExit(f"{path}:{number}: prohibited word {hit}")
    if holes != len(config["theorem_names"]):
        raise SystemExit(f"{challenge}: expected one open proof per compared declaration")


def fail(error):
    raise error


def report(output, names):
    rows = ["# Kernel axioms", "",
            "The theorem types contain the hypotheses. This table lists only kernel axioms.",
            "", "| Declaration | Axioms |", "| --- | --- |"]
    found = set()
    for name, raw in ROW.findall(output):
        if name not in names or name in found:
            raise SystemExit(f"unexpected or duplicate axiom list for {name}")
        found.add(name)
        axioms = {word.strip() for word in raw.split(",") if word.strip()}
        if axioms - ALLOWED:
            raise SystemExit(f"{name}: unexpected axioms {sorted(axioms - ALLOWED)}")
        listed = ", ".join(f"`{a}`" for a in sorted(axioms)) or "None"
        rows.append(f"| `{name}` | {listed} |")
    if not names or sorted(found) != sorted(names):
        raise SystemExit("incomplete axiom output")
    return "\n".join(rows) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--scan", action="store_true", help="scan the Lean sources only")
    modes.add_argument("--markdown", action="store_true", help="write the axiom table to stdout")
    args = parser.parse_args()
    os.chdir(ROOT)
    config = json.loads(Path("comparator.json").read_bytes())
    if args.scan:
        scan(config)
        return
    proc = subprocess.run(["lake", "env", "lean", "PrintAxioms.lean"],
                          stdout=subprocess.PIPE, encoding="utf-8")
    output = proc.stdout
    if proc.returncode:
        print(output, end="")
        raise SystemExit(proc.returncode)
    table = report(output, config["theorem_names"])
    if args.markdown:
        print(table, end="")
    else:
        print(output, end="")
        if Path("AUDIT.md").exists() and Path("AUDIT.md").read_bytes() != table.encode():
            raise SystemExit("AUDIT.md differs from the current kernel axiom report")


if __name__ == "__main__":
    main()
