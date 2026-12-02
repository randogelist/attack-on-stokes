#!/usr/bin/env python3
"""List, plan or stage periodic FDSN declaration checks from the repository checkout.

Examples: packet.py plan FG01; packet.py stage all /new/path.
The stage command creates a Lake workspace with relative links to native sources.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import sys


HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]


def foundation_lock(index, graph):
    catalog = json.loads((REPO / index["foundation_index"]).read_text())
    version = index["foundation"]
    register = json.loads((REPO / catalog["graph_register"]).read_text())
    foundation = register["foundations"][version]
    mathlib = foundation["mathlib"]
    if (mathlib["checked_lean_toolchain"], mathlib["repository"], mathlib["revision"]) != (
        graph["lean_toolchain"], graph["mathlib_repository"], graph["mathlib_revision"]
    ):
        raise ValueError(f"Periodic FDSN graph and {version} foundation differ")
    source = catalog["foundation_manifests"][version]["path"]
    manifest = json.loads((REPO / source).read_text())
    expected = {p["name"]: (p["repository"].removesuffix(".git"), p["revision"])
                for p in foundation["manifest_dependencies"]}
    expected["mathlib"] = ("https://github.com/" + mathlib["repository"], mathlib["revision"])
    packages = manifest["packages"]
    actual = {p["name"]: (p["url"].removesuffix(".git"), p["rev"]) for p in packages}
    direct = [p["name"] for p in packages if not p["inherited"]]
    if actual != expected or len(packages) != len(expected) or direct != ["mathlib"]:
        raise ValueError(f"Package lock differs from the {version} foundation in {source}")
    manifest.update(name="PeriodicFDSNSelection", fixedToolchain=True)
    return source, manifest


def make_plan(index, selector):
    graph = json.loads((REPO / index["graph"]).read_text())
    if selector == "gauge":
        gauge = json.loads((REPO / index["endpoint_source_register"]).read_text())
        wanted = set(gauge["endpoint_order"])
        checks = [row for row in index["selectors"] if row["id"] in wanted]
    else:
        checks = [row for row in index["selectors"] if selector in ("all", row["id"])]
    if not checks:
        raise ValueError(f"Unknown periodic FDSN selector {selector}")
    modules = {row["module"]: row for row in graph["modules"]}
    external = {row["module"] for row in graph["mathlib_boundary"]}
    selected = set()
    pending = [row["owner"] for row in checks]
    while pending:
        module = pending.pop()
        if module in selected:
            continue
        row = modules[module]
        selected.add(module)
        pending.extend(dep for dep in row["imports"] if dep not in external)
    base = Path(graph["consumer_directory"])
    bindings = {name: str(base / row["path"]) for name, row in modules.items() if name in selected}
    for check in checks:
        if bindings[check["owner"]] != check["source_path"]:
            raise ValueError(f"Owner source differs from the register for {check['id']}")
        bindings[check["selector_module"]] = str((HERE / check["selector_path"]).relative_to(REPO))
    for module, path in bindings.items():
        if not (REPO / path).is_file():
            raise ValueError(f"Source file unavailable for {module}: {path}")
    lock_source, manifest = foundation_lock(index, graph)
    return {
        "selector": selector,
        "foundation_manifest_source": lock_source,
        "lake_manifest": manifest,
        "package": index["package"],
        "graph": index["graph"],
        "lean_toolchain": graph["lean_toolchain"],
        "mathlib": {"repository": graph["mathlib_repository"], "revision": graph["mathlib_revision"]},
        "endpoints": [row["id"] for row in checks],
        "project_modules": len(selected),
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
        (destination / "lean-toolchain").write_text(plan["lean_toolchain"] + "\n")
        mathlib = plan["mathlib"]
        roots = json.dumps(list(plan["modules"]), ensure_ascii=False)
        (destination / "lakefile.toml").write_text(
            'name = "PeriodicFDSNSelection"\n'
            'defaultTargets = ["PeriodicFDSNChecks"]\nfixedToolchain = true\n\n'
            '[[require]]\nname = "mathlib"\n'
            f'git = "https://github.com/{mathlib["repository"]}.git"\n'
            f'rev = "{mathlib["revision"]}"\n\n'
            '[[lean_lib]]\nname = "PeriodicFDSNChecks"\n'
            f'roots = {roots}\n'
        )
        (destination / "lake-manifest.json").write_text(json.dumps(plan["lake_manifest"], indent=2) + "\n")
        (destination / "selection.json").write_text(json.dumps(plan, indent=2) + "\n")
    except BaseException:
        shutil.rmtree(destination)
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("list", help="show all declaration selectors")
    for action in ("plan", "stage"):
        command = commands.add_parser(action)
        command.add_argument("selector", help="endpoint ID, gauge (the original eight), or all")
        if action == "stage":
            command.add_argument("destination", type=Path, help="new directory for the linked workspace")
    args = parser.parse_args()
    index = json.loads((HERE / "endpoints.json").read_text())
    if args.command == "list":
        for row in index["selectors"]:
            print(f"{row['id']}  {row['declaration']}")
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
