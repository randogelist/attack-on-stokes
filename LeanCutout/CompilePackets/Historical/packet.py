#!/usr/bin/env python3
"""List, plan or stage historical declaration selectors using the Batch 71 import graphs."""

import argparse
import json
import os
from pathlib import Path
import shutil
import sys


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def selection(contexts, selector):
    for context_id, context in contexts.items():
        endpoints = context["endpoints"]
        if selector == context_id:
            return context_id, context, endpoints
        for endpoint in endpoints:
            if selector == endpoint["id"]:
                return context_id, context, [endpoint]
    raise ValueError(f"Unknown selector {selector!r}. Use 'list' to see package and endpoint IDs.")


def module_plan(graph, endpoints, foundation, overrides):
    """Emit the chosen providers once in dependency order, preserving public module names."""
    nodes = graph["nodes"]
    ordered = {}
    visiting = set()

    def visit(module):
        if module in ordered:
            return
        if module in visiting:
            raise ValueError(f"Import cycle at {module}")
        visiting.add(module)
        binding = overrides.get(module, module)
        node = nodes[binding]
        for dependency in node["imports"]:
            if dependency in nodes:
                visit(dependency)
            elif dependency not in foundation["modules"]:
                raise ValueError(f"Unresolved import {dependency} in {module}")
        visiting.remove(module)
        ordered[module] = node["path"]

    for endpoint in endpoints:
        module = endpoint["module"]
        if module not in graph["roots"] or nodes[module]["path"] != endpoint["source_path"]:
            raise ValueError(f"Definition path differs from the package graph for {endpoint['id']}")
        visit(module)
    return ordered


def lake_libraries(bindings, settings, selectors):
    """Preserve the Modified NSE overlay and material package's distinct option scopes."""
    if "overlay" not in settings:
        return [{"name": "HistoricalChecks", "modules": list(bindings)}]
    overlay = settings["overlay"]
    base = settings["base"]
    checks = {"name": "HistoricalChecks", "modules": list(selectors)}
    overlay_lib = {"name": overlay["library"], "modules": [], "weakLeanArgs": overlay["weakLeanArgs"]}
    base_lib = {"name": base["library"], "modules": [], "leanOptions": base["leanOptions"]}
    prefix = overlay["source_directory"] + "/"
    for module, path in bindings.items():
        if module not in selectors:
            owner = overlay_lib if path.startswith(prefix) else base_lib
            owner["modules"].append(module)
    return [lib for lib in (checks, overlay_lib, base_lib) if lib["modules"]]


def lake_manifest(manifest_path, foundation):
    """Check all package revisions before using an archived or reconstructed lock."""
    manifest = read_json(REPO / manifest_path)
    expected = {p["name"]: (p["repository"].removesuffix(".git"), p["revision"])
                for p in foundation["manifest_dependencies"]}
    mathlib = foundation["mathlib"]
    expected["mathlib"] = ("https://github.com/" + mathlib["repository"], mathlib["revision"])
    actual = {p["name"]: (p["url"].removesuffix(".git"), p["rev"]) for p in manifest["packages"]}
    if actual != expected or len(actual) != len(manifest["packages"]):
        raise ValueError(f"Package revisions or repositories differ from the foundation in {manifest_path}")
    manifest.update(name="HistoricalSelection", fixedToolchain=True)
    return manifest


def make_plan(index, selector):
    context_id, context, endpoints = selection(index["contexts"], selector)
    graph = read_json(REPO / context["graph"])
    register = read_json(REPO / index["graph_register"])
    version = context["foundation"]
    if version != graph["foundation"]:
        raise ValueError(f"Foundation differs from the package graph for {context_id}")
    foundation = register["foundations"][version]
    view = context["graph_view"]
    overrides = graph["launcher_view"]["overrides"] if view == "launcher_view" else {}
    bindings = module_plan(graph, endpoints, foundation, overrides)
    for endpoint in endpoints:
        module = endpoint["selector_module"]
        if module in bindings:
            raise ValueError(f"Duplicate selector module {module}")
        bindings[module] = str((HERE / endpoint["selector_path"]).relative_to(REPO))
    for module, path in bindings.items():
        if not (REPO / path).is_file():
            raise ValueError(f"Source file unavailable for {module}: {path}")
    launcher = context.get("launcher_settings", {})
    lock = index["foundation_manifests"][version]
    return {
        "selector": selector,
        "context": context_id,
        "package": context["package"],
        "graph": context["graph"],
        "view": view,
        "foundation": version,
        "lean_toolchain": foundation["mathlib"]["checked_lean_toolchain"],
        "lean_revision": foundation["lean"]["revision"],
        "mathlib": {key: foundation["mathlib"][key] for key in ("repository", "revision")},
        "foundation_basis": graph["foundation_basis"],
        "foundation_manifest_source": lock["source"],
        "lake_manifest": lake_manifest(lock["path"], foundation),
        "launcher_settings": launcher,
        "lake_libraries": lake_libraries(bindings, launcher, [ep["selector_module"] for ep in endpoints]),
        "endpoints": [endpoint["id"] for endpoint in endpoints],
        "modules": bindings,
    }


def stage(plan, destination):
    destination = destination.resolve()
    destination.mkdir(parents=True, exist_ok=False)
    try:
        for module, source in plan["modules"].items():
            target = destination / (module.replace(".", "/") + ".lean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(os.path.relpath(REPO / source, target.parent))
        (destination / "lean-toolchain").write_text(plan["lean_toolchain"] + "\n", encoding="utf-8")
        libraries = plan["lake_libraries"]
        targets = json.dumps([library["name"] for library in libraries])
        mathlib = plan["mathlib"]
        lint = "builtinLint = false\n" if plan["launcher_settings"].get("builtinLint") is False else ""
        lakefile = (
            'name = "HistoricalSelection"\n'
            f'defaultTargets = {targets}\nfixedToolchain = true\n{lint}\n'
            '[[require]]\nname = "mathlib"\n'
            f'git = "https://github.com/{mathlib["repository"]}.git"\n'
            f'rev = "{mathlib["revision"]}"\n'
        )
        for library in libraries:
            # Exact globs give each staged module one owner even when module prefixes overlap.
            lakefile += f'\n[[lean_lib]]\nname = "{library["name"]}"\nroots = []\n'
            lakefile += f'globs = {json.dumps(library["modules"])}\n'
            if "weakLeanArgs" in library:
                lakefile += f'weakLeanArgs = {json.dumps(library["weakLeanArgs"])}\n'
            if "leanOptions" in library:
                lakefile += f'leanOptions = {json.dumps(library["leanOptions"])}\n'
        (destination / "lakefile.toml").write_text(lakefile, encoding="utf-8")
        (destination / "lake-manifest.json").write_text(json.dumps(plan["lake_manifest"], indent=2) + "\n",
                                                        encoding="utf-8")
        (destination / "selection.json").write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")
    except BaseException:
        shutil.rmtree(destination)
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("list", help="show package IDs and individual declaration selectors")
    plan_parser = commands.add_parser("plan", help="print one selection and its pinned source bindings")
    plan_parser.add_argument("selector", help="endpoint or package ID")
    stage_parser = commands.add_parser("stage", help="stage relative source links in a new directory")
    stage_parser.add_argument("selector", help="endpoint or package ID")
    stage_parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    index = read_json(HERE / "endpoints.json")
    if args.command == "list":
        for context_id, context in index["contexts"].items():
            print(f"{context_id}  {context['package']}  (Lean {context['foundation']})")
            for endpoint in context["endpoints"]:
                print(f"  {endpoint['id']}  {endpoint['declaration']}")
        return
    plan = make_plan(index, args.selector)
    if args.command == "plan":
        print(json.dumps(plan, indent=2))
    else:
        stage(plan, args.destination)
        print(args.destination.resolve())


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(str(exc))
