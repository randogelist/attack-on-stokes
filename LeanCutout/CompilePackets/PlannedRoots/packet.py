#!/usr/bin/env python3
"""Stage declaration checks from the recovered Batch 69 source graphs."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from packet_workspace import module_plan, read_json, selection, stage_workspace


def registered_graph(context):
    """Select the archive launcher bindings or the exact Git revision from the Batch 69 registers."""
    registers = [read_json(REPO / path) for path in context["registers"]]
    tools = {(r["lean_toolchain"], r["mathlib_revision"]) for r in registers}
    if len(tools) != 1:
        raise ValueError("Selected source registers use different foundations")
    rows = [s for r in registers for s in r["sources"]]
    if "route" in context:
        bindings = registers[0]["route_resolutions"][context["route"]]["module_to_path"]
        by_path = {row["path"]: row for row in rows}
        nodes = {module: by_path[path] for module, path in bindings.items()}
    else:
        selected = [s for s in rows if s["source_revision"] == context["source_revision"]]
        nodes = {s["module"]:s for s in selected}
        if len(selected) != len(nodes):
            raise ValueError("Multiple source paths for one selected module")
    toolchain, revision = tools.pop()
    external = {m["module"] for r in registers for m in r["external_mathlib"]
                if m["source_revision"] == revision}
    return {"roots": [ep["module"] for ep in context["endpoints"]], "nodes": nodes,
            "external_mathlib": external, "lean_toolchain": toolchain, "mathlib_revision": revision}


def library_plan(context, source_modules, targets):
    checks = {"name": "PlannedRoots", "modules": list(targets.values())}
    if "overlay_source_prefix" not in context:
        return [{"name": "PlannedSources", "modules": list(source_modules)}, checks]
    overlay, base = [], []
    for module, path in source_modules.items():
        group = overlay if path.startswith(context["overlay_source_prefix"]) else base
        group.append(module)
    return [{"name": "MaterialSources", "modules": base, "leanOptions": context["base_options"]},
            {"name": "ModifiedNSEBundle", "modules": overlay, "weakLeanArgs": context["overlay_args"]}, checks]


def make_plan(contexts, selectors):
    requests = [selection(contexts, name) for name in selectors]
    context_id, context, _ = requests[0]
    if any(name != context_id for name, _, _ in requests):
        raise ValueError("Stage selections from different contexts in separate directories")
    requested = {ep["id"] for _, _, rows in requests for ep in rows}
    endpoints = [ep for ep in context["endpoints"] if ep["id"] in requested]
    graph = registered_graph(context)
    modules = module_plan(graph, endpoints, graph["external_mathlib"], {})
    targets = {ep["id"]: ep["selector_module"] for ep in endpoints}
    libraries = library_plan(context, modules, targets)
    for ep in endpoints:
        modules[ep["selector_module"]] = str((HERE / ep["selector_path"]).relative_to(REPO))
    for module, path in modules.items():
        if not (REPO / path).is_file():
            raise ValueError(f"Missing source for {module}: {path}")
    manifest = read_json(REPO / context["lockfile"])
    mathlib = next(dep for dep in manifest["packages"] if dep["name"] == "mathlib")
    if mathlib["rev"] != graph["mathlib_revision"]:
        raise ValueError("The Mathlib lock differs from the selected source graph")
    manifest.update(name="Planned" + context_id, fixedToolchain=True)
    return {"context": context_id, "registers": context["registers"], "foundation_lock": context["lockfile"],
            "lean_toolchain": graph["lean_toolchain"], "mathlib_revision": graph["mathlib_revision"],
            "lake_manifest": manifest, "lake_libraries": libraries, "targets": targets, "modules": modules,
            "builtinLint": context.get("builtinLint", True)}


def lakefile(plan):
    lines = [f'name = {json.dumps(plan["lake_manifest"]["name"])}', 'defaultTargets = ["PlannedRoots"]',
             'fixedToolchain = true']
    if not plan["builtinLint"]:
        lines.append('builtinLint = false')
    for dep in plan["lake_manifest"]["packages"]:
        if not dep["inherited"]:
            lines.extend(["", "[[require]]", f'name = {json.dumps(dep["name"])}',
                          f'scope = {json.dumps(dep["scope"])}', f'git = {json.dumps(dep["url"])}',
                          f'rev = {json.dumps(dep["inputRev"])}'])
    for lib in plan["lake_libraries"]:
        lines.extend(["", "[[lean_lib]]", f'name = {json.dumps(lib["name"])}', 'roots = []',
                      f'globs = {json.dumps(lib["modules"])}'])
        if "weakLeanArgs" in lib:
            lines.append(f'weakLeanArgs = {json.dumps(lib["weakLeanArgs"])}')
        if "leanOptions" in lib:
            # Lake decodes option-name strings in pairs as hierarchical Lean names.
            lines.append(f'leanOptions = {json.dumps(list(lib["leanOptions"].items()))}')
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("list")
    for action in ("plan", "stage"):
        sub = commands.add_parser(action)
        sub.add_argument("selectors", nargs="+", help="one context or one or more declarations in that context")
        if action == "stage":
            sub.add_argument("destination", type=Path, help="new directory for the stage")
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
