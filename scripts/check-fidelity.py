#!/usr/bin/env python3
"""Check the source manifest, allowed port transformations, and public targets."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULES = ROOT / "ChessPerfectPlay/StrategyTransfer"
manifest = json.loads((ROOT / "source-provenance.json").read_text())
config = json.loads((ROOT / "comparator.json").read_text())
parser = argparse.ArgumentParser()
parser.add_argument("--original", type=Path, help="W008 source worktree")
args = parser.parse_args()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def port(text, filename):
    text = re.sub(r"^import (.+)$", r"public import \1", text, flags=re.M)
    imports = list(re.finditer(r"^public import .+$", text, re.M))
    first, last = imports[0].start(), imports[-1].end()
    text = (text[:first] + "module\n\n" + text[first:last] +
            "\n\n@[expose] public section" + text[last:])
    aliases = {"if_pos":"ite_eq_left", "if_neg":"ite_eq_right",
               "if_true":"ite_true", "if_false":"ite_false"}
    text = re.sub(r"\b(if_pos|if_neg|if_true|if_false)\b", lambda m: aliases[m.group()], text)
    if filename == "Kernel.lean":
        # Mathlib.Logic.Basic was removed by the new Mathlib version.
        assert text.count("public import Mathlib.Logic.Basic") == 1
        text = text.replace("public import Mathlib.Logic.Basic", "public import Mathlib")
    return text


if args.original:
    old_inventory = args.original / "workstreams/W008-strategy-transfer/evidence/snapshot.sha256"
    assert digest(old_inventory) == manifest["w008_manifest_sha256"]
    old_hashes = {name: h for h,name in
                  (line.split("  ", 1) for line in old_inventory.read_text().splitlines())}

paths = set()
for record in manifest["files"]:
    path = ROOT / record["path"]
    paths.add(path)
    assert digest(path) == record["ported_sha256"], path
    if args.original:
        old = args.original / record["path"]
        assert digest(old) == old_hashes[record["path"]] == record["original_sha256"], old
        assert path.read_text() == port(old.read_text(), old.name), path
for record in manifest["new_modules"]:
    path = ROOT / record["path"]
    paths.add(path)
    assert digest(path) == record["sha256"], path
assert paths == set(MODULES.glob("*.lean"))
assert len(manifest["files"]) == 7 and len(manifest["new_modules"]) == 1
print("PASS seven pinned W008 proof modules and one sharpness presentation corollary")
if args.original:
    print("PASS original hashes, W008 inventory binding and exact permitted source transformations")

subprocess.run([sys.executable, str(ROOT / "scripts/make-challenge.py"), "--check"], check=True)
challenge = (ROOT / "Challenge.lean").read_text()
assert re.findall(r"^(?:public )?import (.+)$", challenge, re.M) == ["Mathlib"]
assert challenge.count("\n  sorry\n") == len(config["theorem_names"]) == 16
assert len(challenge.splitlines()) <= 1000 and len(challenge.encode()) <= 100*1024
assert set(config["permitted_axioms"]) == {"propext","Quot.sound","Classical.choice"}

for path in [*ROOT.glob("*.lean"), *MODULES.glob("*.lean"), *ROOT.glob("scripts/*.lean")]:
    if ".lake" in path.parts:
        continue
    assert not path.is_symlink()
    source = path.read_text()
    assert re.search(r"^module\s*$", source, re.M), path
    assert len(source.splitlines()) <= 10000, path
    if path == ROOT / "Challenge.lean":
        continue
    code = re.sub(r"/-[\s\S]*?-/", "", source)
    code = re.sub(r'--[^\n]*|"[^"\n]*"', "", code)
    assert not re.search(r"\b(sorry|admit|sorryAx|native_decide|ofReduceBool)\b|(?m:^\s*axiom\s)", code), path
    assert all(line == line.rstrip() for line in source.splitlines()), path
print("PASS Challenge imports and limits, module headers, whitespace, and proof source trust scan")
