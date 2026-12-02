"""Shared source graph traversal and staging for native declaration packets."""
import json
import os
import shutil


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


def module_plan(graph, endpoints, external_modules, overrides):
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
            elif dependency not in external_modules:
                raise ValueError(f"Unresolved import {dependency} in {module}")
        visiting.remove(module)
        ordered[module] = node["path"]

    for endpoint in endpoints:
        module = endpoint["module"]
        if module not in graph["roots"] and endpoint.get("owner_scope") != "dependency":
            raise ValueError(f"Unregistered selector owner {module} for {endpoint['id']}")
        provider = overrides.get(module, module)
        if provider not in nodes or nodes[provider]["path"] != endpoint["source_path"]:
            raise ValueError(f"Definition path differs from the package graph for {endpoint['id']}")
        visit(module)
    return ordered


def stage_workspace(repository, plan, destination, lakefile):
    destination = destination.resolve()
    destination.mkdir(parents=True, exist_ok=False)
    try:
        for module, source in plan["modules"].items():
            target = destination / (module.replace(".", "/") + ".lean")
            target.parent.mkdir(parents=True, exist_ok=True)
            target.symlink_to(os.path.relpath(repository / source, target.parent))
        (destination / "lean-toolchain").write_text(plan["lean_toolchain"] + "\n", encoding="utf-8")
        (destination / "lakefile.toml").write_text(lakefile, encoding="utf-8")
        (destination / "lake-manifest.json").write_text(json.dumps(plan["lake_manifest"], indent=2) + "\n",
                                                        encoding="utf-8")
        (destination / "selection.json").write_text(json.dumps(plan, indent=2) + "\n", encoding="utf-8")
    except BaseException:
        shutil.rmtree(destination)
        raise
