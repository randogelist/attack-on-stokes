#!/usr/bin/env python3
"""Replay the native compact GRH declaration audit in the retained Leaner workspace."""
import argparse
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent
output = root / "compact-receipt"
output.mkdir(exist_ok=True)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--regenerate", action="store_true", help="Regenerate the original type snapshots from the pinned release first.")
args = parser.parse_args()

def run(script, label, *options):
    log = output / (label + ".log")
    with log.open("w") as stream:
        result = subprocess.run([sys.executable, str(root / script), *options], cwd=root,
                                stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(f"{label} exited with {result.returncode}. See {log}")
    return log.read_text()

if args.regenerate:
    run("compact-types.py", "original-inventory", "old")
    run("typesnap.py", "original-snapshot", "old", "full")
    run("adelic-stable.py", "original-adelic", "old")
log = run("typesnap.py", "declarations-and-endpoints", "new")
pairs = [line.split("\t") for line in (root / "compact-matcher-renames.tsv").read_text().splitlines()]
expected_raw = {"Missing " + name for name, new_name in pairs} | {"Type differs adelicSum.eq_1"}
actual_raw = set((root / "types-baseline/results").read_text().splitlines())
if actual_raw != expected_raw or "Compared 19201 public declaration types" not in log:
    raise RuntimeError(f"Unexpected declaration comparison. See {root / 'types-baseline/results'}")
expected_axioms = "[propext, Classical.choice, Quot.sound]"
endpoints = [s for s in log.splitlines() if "depends on axioms:" in s]
if len(endpoints) != 5 or any(not s.endswith(expected_axioms) for s in endpoints):
    raise RuntimeError(f"Five endpoint axiom sets expected. See {output / 'declarations-and-endpoints.log'}")
eq = run("adelic-stable.py", "generated-equation", "new")
if "proof naming: true" not in eq:
    raise RuntimeError("The kernel did not accept the normalized original generated equation")
matches = run("compact-matchers.py", "generated-matchers", "new")
if "All 13 original generated matcher types are definitionally equal" not in matches:
    raise RuntimeError("The old matcher types did not compare equal")
print("19214 original distinct declaration types accounted for")
print("19201 preserved at the original names including the normalized generated equation")
print("13 compiler-generated matchers have verified new names")
print(*endpoints, sep="\n")
