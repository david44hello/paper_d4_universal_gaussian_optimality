#!/usr/bin/env python3
"""Check the safe declarations in the library and solution on one shared export."""
# Copyright (C) Dave Goel 2026--now. See LICENSE.
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
DECL = tuple(('{"' + key + '":').encode() for key in
             ("axiom", "def", "thm", "opaque", "quot", "inductive"))


def name_parts(literal):
    # A quoted dot belongs to its component. Unquoted digits give numeric components.
    parts = []
    pos = 0
    while pos < len(literal):
        if literal[pos] == "«":
            end = literal.index("»", pos + 1) + 1
            parts.append(literal[pos + 1:end - 1])
        else:
            end = literal.find(".", pos)
            if end == -1:
                end = len(literal)
            part = literal[pos:end]
            parts.append(int(part) if re.fullmatch("[0-9]+", part) else part)
        if end < len(literal) and literal[end] != ".":
            raise ValueError(f"invalid name {literal}")
        pos = end + 1
    return tuple(parts)


def inventory(export, requested):
    names = {0: ()}
    found, axioms = set(), set()
    records = quotients = extra_members = 0
    digest = hashlib.sha256()
    with export.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if line.startswith(b'{"in":'):
                record = json.loads(line)
                node = record.get("str") or record["num"]
                component = node["str"] if "str" in node else int(node["i"])
                names[record["in"]] = names[node["pre"]] + (component,)
            elif line.startswith(DECL):
                (kind, body), = json.loads(line).items()
                records += 1
                if kind == "inductive":
                    members = body["types"] + body["ctors"] + body["recs"]
                    extra_members += len(members) - 1
                    found.update(names[entry["name"]] for entry in members)
                else:
                    found.add(names[body["name"]])
                    quotients += kind == "quot"
                    if kind == "axiom":
                        axioms.add(".".join(map(str, names[body["name"]])))
    missing = [name for name in requested if name_parts(name) not in found]
    if not requested or not records or missing or axioms - STANDARD:
        raise SystemExit(f"incomplete export or unexpected axioms: {missing[:5]}, {sorted(axioms)}")
    print(f"{len(requested)} names checked, {records} records, axioms {sorted(axioms)}")
    print(f"{digest.hexdigest()}  {export}")
    return records, records - max(0, quotients - 1), records + extra_members, digest.digest()


def run_checked(work, label, command, pattern):
    path = work / (label + ".log")
    print(label, flush=True)
    with path.open("wb") as log:
        subprocess.run(command, stdout=log, stderr=subprocess.STDOUT, check=True)
    if not re.search(pattern, path.read_text(encoding="utf-8"), re.M):
        raise SystemExit(f"missing acceptance or wrong declaration count in {path}")


def main(bin_dir, solution):
    work = Path(tempfile.mkdtemp(prefix="replay.", dir=".lake")).resolve()
    print(f"Replay files in {work}", flush=True)
    modules = ["Torus", solution]
    modules.extend(".".join(p.with_suffix("").parts) for p in sorted(Path("Torus").rglob("*.lean")))
    oleans = [".lake/build/lib/lean/" + name.replace(".", "/") + ".olean" for name in modules]
    (work / "modules.txt").write_text("\n".join(modules) + "\n", encoding="utf-8")
    with (work / "excluded.log").open("wb") as log:
        names = subprocess.check_output([bin_dir / "lean", "--run", "scripts/ListConstants.lean",
                                         *oleans], stderr=log, encoding="utf-8").splitlines()
    if not names or not all(names):
        raise SystemExit("empty declaration inventory or name")
    # Imported modules can generate the same equation or congruence theorem.
    # The linked environment exports each name once. Retain every occurrence.
    (work / "occurrences.txt").write_text("\n".join(names) + "\n", encoding="utf-8")
    total = len(names)
    names = list(dict.fromkeys(names))
    print(f"{total} module entries, {len(names)} distinct environment names", flush=True)
    (work / "names.txt").write_text("\n".join(names) + "\n", encoding="utf-8")
    export = work / "library.ndjson"
    with export.open("wb") as stream:
        subprocess.run(["lake", "env", bin_dir / "leanexport", *modules, "--", *names],
                       stdout=stream, check=True)
    records, l4l, nano, digest = inventory(export, names)
    config = work / "nanoda.json"
    config.write_text(json.dumps(dict(export_file_path=str(export), use_stdin=False,
        permitted_axioms=sorted(STANDARD), unpermitted_axiom_hard_error=True, num_threads=1,
        nat_extension=True, string_extension=True, print_success_message=True,
        pp_to_stdout=True)), encoding="utf-8")
    jobs = int(os.environ.get("REPLAY_JOBS", "1"))
    if not 1 <= jobs <= 4:
        raise SystemExit("REPLAY_JOBS must be between 1 and 4")
    commands = []
    checkers = {"bundled": bin_dir / "nanoda_bin"}
    if os.environ.get("NANODA_BIN"):
        other = Path(os.environ["NANODA_BIN"]).resolve(strict=True)
        if other.samefile(checkers["bundled"]):
            raise SystemExit("NANODA_BIN must identify a separate executable")
        checkers["standalone"] = other
    else:
        print("No NANODA_BIN supplied. Standalone NanoDa will not run.")
    for label, binary in checkers.items():
        help_text = subprocess.check_output([binary, "--help"], stderr=subprocess.STDOUT, text=True)
        print(binary, help_text.splitlines()[0])
        commands.append(("nanoda-" + label, [binary, config],
                         f"^Checked {nano} declarations with no errors$"))
    commands.append(("lean4lean", [bin_dir / "lean4lean", "--import", export],
                     rf"^checked {l4l} declarations\b"))
    for name in ("con-leche", "con-ron"):
        commands.append((name, [bin_dir / name, "--jobs=1", export],
                         rf"^{name}: accepted {records} declarations\b"))
    for name in ("leanchecker", "leanchecker-paranoid"):
        commands.append((name, [bin_dir / name, "--from-export", export],
                         "Lean default kernel accepts"))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        tasks = [pool.submit(run_checked, work, *command) for command in commands]
        for task in tasks:
            task.result()
    with export.open("rb") as stream:
        if hashlib.file_digest(stream, "sha256").digest() != digest:
            raise SystemExit("export changed during verification")


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2])
