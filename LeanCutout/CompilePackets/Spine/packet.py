#!/usr/bin/env python3
"""List, plan or stage the GGH Spine declaration checks and their shared native sources."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from packet_workspace import module_plan, read_json, selection, stage_workspace


def make_plan(contexts, selectors):
    graph_path = contexts["Spine"]["graph"]
    graph = read_json(REPO / graph_path)
    requested = {ep["id"] for selector in selectors for ep in selection(contexts, selector)[2]}
    endpoints = [ep for ep in contexts["Spine"]["endpoints"] if ep["id"] in requested]
    # Stage the current CriticalStokes import in dependency order alongside the archived graph.
    algebra = "Spine.M01.AddSub"
    graph["nodes"][algebra] = {"path": "Spine/M01/AddSub.lean", "imports": []}
    graph["nodes"]["Spine.M01.CriticalStokes"]["imports"] = ["GGH", algebra]
    picard = "Spine.M02.Picard"
    metric = ["Mathlib.Analysis.SpecificLimits.Basic", "Mathlib.Topology.MetricSpace.Lipschitz"]
    graph["nodes"][picard] = {"path": "Spine/M02/Picard.lean", "imports": metric}
    graph["nodes"]["Spine.M02.CriticalFixedPoint"]["imports"] = [
        "Spine.M01.CriticalStokes", "Spine.M02.CriticalAdmission", picard,
    ]
    modules = module_plan(graph, endpoints, set(graph["external_mathlib"]).union(metric), {})
    targets = {}
    for ep in endpoints:
        targets[ep["id"]] = ep["selector_module"]
        modules[ep["selector_module"]] = str((HERE / ep["selector_path"]).relative_to(REPO))
    for module, path in modules.items():
        if not (REPO / path).is_file():
            raise ValueError(f"Missing source for {module}: {path}")

    foundation = graph["foundation"]
    environment = read_json(REPO / graph["profile"]["environment"])
    if (environment["toolchain"], environment["mathlib_commit"]) != (
        foundation["lean_toolchain"], foundation["mathlib_revision"]
    ):
        raise ValueError("The selected graph and the native Spine foundation differ")
    lock_path = contexts["Spine"]["lockfile"]
    lock = read_json(REPO / lock_path)
    direct = [dep for dep in lock["packages"] if not dep["inherited"]]
    if len(direct) != 1 or (direct[0]["name"], direct[0]["rev"]) != ("mathlib", foundation["mathlib_revision"]):
        raise ValueError(f"The selected Mathlib dependency differs from the Spine foundation in {lock_path}")
    lock.update(name="SpineSelection", fixedToolchain=True)
    return {
        "context": "Spine", "graph": graph_path, "lean_toolchain": foundation["lean_toolchain"],
        "mathlib_revision": foundation["mathlib_revision"], "foundation_lock": lock_path,
        "lake_manifest": lock, "targets": targets, "modules": modules,
    }


def lakefile(plan):
    lock = plan["lake_manifest"]
    mathlib = next(dep for dep in lock["packages"] if dep["name"] == "mathlib")
    return (
        'name = "SpineSelection"\ndefaultTargets = ["SpineChecks"]\nfixedToolchain = true\n\n'
        '[[require]]\nname = "mathlib"\n'
        f'git = {json.dumps(mathlib["url"])}\nrev = {json.dumps(mathlib["inputRev"])}\n\n'
        '[[lean_lib]]\nname = "SpineChecks"\nroots = []\n'
        f'globs = {json.dumps(list(plan["modules"]))}\n'
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("list", help="list all 79 individual declaration checks")
    for action in ("plan", "stage"):
        command = commands.add_parser(action)
        command.add_argument("selectors", nargs="+", help="one or more SP selectors, or Spine for all 79")
        if action == "stage":
            command.add_argument("destination", type=Path, help="new directory for the linked Lake workspace")
    args = parser.parse_args()
    contexts = read_json(HERE / "endpoints.json")["contexts"]
    if args.command == "list":
        for ep in contexts["Spine"]["endpoints"]:
            print(f"{ep['id']}  {ep['declaration']}")
        return
    plan = make_plan(contexts, args.selectors)
    if args.command == "plan":
        print(json.dumps(plan, indent=2))
    else:
        stage_workspace(REPO, plan, args.destination, lakefile(plan))
        print(args.destination.resolve())


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(str(exc))
