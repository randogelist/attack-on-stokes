#!/usr/bin/env python3
"""Stage two pinned periodic Methboke endpoint checks."""
import argparse
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from packet_workspace import read_json, stage_workspace


def verify_blob(path, expected):
    data = path.read_bytes()
    if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != expected:
        raise ValueError(f"{path} differs from its pinned upstream Git blob.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new directory for the linked Lake workspace")
    args = parser.parse_args()
    register = read_json(HERE / "endpoints.json")
    revisions = {"main": register["upstream_revision"], "earlier": register["earlier_cutout"]}
    modules = {}
    for line in (HERE / "sources.tsv").read_text().splitlines()[1:]:
        blob, origin, path = line.split("\t")
        local = Path("LeanCutout/Methboke") / revisions[origin] / "Material" / path
        verify_blob(REPO / local, blob)
        module = path.removeprefix("_vendor/").removesuffix(".lean").replace("/", ".")
        if module in modules:
            raise ValueError(f"Duplicate module {module}")
        modules[module] = str(local)
    for endpoint in register["endpoints"]:
        modules[endpoint["selector_module"]] = str((HERE / endpoint["selector_path"]).relative_to(REPO))

    lockfile = REPO / register["lockfile"]
    verify_blob(lockfile, register["lockfile_git_blob"])
    manifest = read_json(lockfile)
    mathlib = next(dep for dep in manifest["packages"] if dep["name"] == "mathlib")
    manifest.update(name="PeriodicFDSNSelection", fixedToolchain=True)
    plan = {
        "upstream_revision": register["upstream_revision"],
        "lean_toolchain": register["lean_toolchain"],
        "lake_manifest": manifest,
        "modules": modules,
        "endpoints": [ep["id"] for ep in register["endpoints"]],
    }
    lakefile = (
        'name = "PeriodicFDSNSelection"\ndefaultTargets = ["RemoteMethbokeChecks"]\n'
        'fixedToolchain = true\n\n[[require]]\nname = "mathlib"\n'
        f'git = {json.dumps(mathlib["url"])}\nrev = {json.dumps(mathlib["rev"])}\n'
        '\n[[lean_lib]]\nname = "RemoteMethbokeChecks"\nroots = []\n'
        f'globs = {json.dumps(list(modules))}\n'
    )
    stage_workspace(REPO, plan, args.destination, lakefile)


if __name__ == "__main__":
    main()
