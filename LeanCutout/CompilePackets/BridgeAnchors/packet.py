#!/usr/bin/env python3
"""List, plan and stage the Batch 73 bridge-anchor checks at their native foundations."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from packet_workspace import module_plan, read_json, selection, stage_workspace


def make_plan(contexts, selectors):
    requests = [selection(contexts, name) for name in selectors]
    context_id, context, _ = requests[0]
    if any(name != context_id for name, _, _ in requests):
        raise ValueError("Methboke and Euler require separate workspaces and dependency caches.")
    requested = {ep["id"] for _, _, rows in requests for ep in rows}
    endpoints = [ep for ep in context["endpoints"] if ep["id"] in requested]
    graph = read_json(REPO / context["graph"])
    foundation = graph["foundation"]
    modules = module_plan(graph, endpoints, set(graph["external_mathlib"]), {})
    for ep in endpoints:
        modules[ep["selector_module"]] = str((HERE / ep["selector_path"]).relative_to(REPO))
    for module, path in modules.items():
        if not (REPO / path).is_file():
            raise ValueError(f"Missing source for {module}: {path}")

    manifest = read_json(REPO / context["lockfile"])
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    repo = mathlib["url"].removeprefix("https://github.com/").removesuffix(".git")
    if (repo, mathlib["rev"]) != (foundation["mathlib_repository"], foundation["mathlib_revision"]):
        raise ValueError(f"The {context_id} dependency lock differs from the graph foundation.")
    # Keep every selected upstream dependency and its metadata. Only rebind the root package.
    manifest.update(name="BridgeAnchor" + context_id, fixedToolchain=True)
    return {
        "context": context_id,
        "graph": context["graph"],
        "lean_toolchain": foundation["lean_toolchain"],
        "mathlib_revision": mathlib["rev"],
        "foundation_lock": context["lockfile"],
        "lake_manifest": manifest,
        "source_lean_options": foundation.get("lean_options", {}),
        "targets": {ep["id"]: ep["selector_module"] for ep in endpoints},
        "modules": modules,
    }


def lakefile(plan):
    lock = plan["lake_manifest"]
    lines = [
        f'name = {json.dumps(lock["name"])}',
        'defaultTargets = ["BridgeAnchors"]',
        "fixedToolchain = true",
    ]
    for dep in lock["packages"]:
        if dep["inherited"]:
            continue
        lines.extend(["", "[[require]]", f'name = {json.dumps(dep["name"])}',
                      f'scope = {json.dumps(dep["scope"])}', f'git = {json.dumps(dep["url"])}',
                      f'rev = {json.dumps(dep["inputRev"])}'])

    wrapper_modules = list(plan["targets"].values())
    source_modules = [name for name in plan["modules"] if name not in wrapper_modules]
    # Explicit module globs preserve option scope and give each source exactly one Lake owner.
    for library, modules, options in [
        ("BridgeSources", source_modules, plan["source_lean_options"]),
        ("BridgeAnchors", wrapper_modules, {}),
    ]:
        lines.extend(["", "[[lean_lib]]", f'name = "{library}"', "roots = []",
                      f"globs = {json.dumps(modules)}"])
        if options:
            lines.append("[lean_lib.leanOptions]")
            lines.extend(f"{json.dumps(key)} = {json.dumps(value)}" for key, value in options.items())
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("list", help="list contexts and their independent checks")
    for action in ("plan", "stage"):
        sub = commands.add_parser(action)
        sub.add_argument("selectors", nargs="+", help="one context or one or more checks from the same context")
        if action == "stage":
            sub.add_argument("destination", type=Path, help="new directory for shared source links and one Lake build")
    args = parser.parse_args()
    contexts = read_json(HERE / "endpoints.json")["contexts"]
    if args.command == "list":
        for name, context in contexts.items():
            print(name)
            for ep in context["endpoints"]:
                print(f'  {ep["id"]}  {ep["declaration"]}')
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
