"""List, plan and stage checks whose native source graph and dependency lock are recorded together."""

import argparse
import json
from pathlib import Path

from packet_workspace import module_plan, read_json, selection, stage_workspace


class SourcePacket:
    def __init__(self, directory, *, package_prefix, source_library, check_library, mixed_contexts_error, description):
        self.directory = directory
        self.repository = directory.parents[2]
        self.package_prefix = package_prefix
        self.source_library = source_library
        self.check_library = check_library
        self.mixed_contexts_error = mixed_contexts_error
        self.description = description

    def make_plan(self, contexts, selectors):
        requests = [selection(contexts, name) for name in selectors]
        context_id, context, _ = requests[0]
        if any(name != context_id for name, _, _ in requests):
            raise ValueError(self.mixed_contexts_error)
        requested = {ep["id"] for _, _, rows in requests for ep in rows}
        endpoints = [ep for ep in context["endpoints"] if ep["id"] in requested]
        graph = read_json(self.repository / context["graph"])
        foundation = graph["foundation"]
        modules = module_plan(graph, endpoints, set(graph["external_mathlib"]).union(graph.get("external_lean", [])), {})
        for ep in endpoints:
            modules[ep["selector_module"]] = str((self.directory / ep["selector_path"]).relative_to(self.repository))
        for module, path in modules.items():
            if not (self.repository / path).is_file():
                raise ValueError(f"Missing source for {module}: {path}")

        manifest = read_json(self.repository / context["lockfile"])
        mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
        repo = mathlib["url"].removeprefix("https://github.com/").removesuffix(".git")
        if (repo, mathlib["rev"]) != (foundation["mathlib_repository"], foundation["mathlib_revision"]):
            raise ValueError(f"The {context_id} dependency lock differs from the graph foundation.")
        # Keep every selected upstream dependency and its metadata. Only rebind the root package.
        manifest.update(name=self.package_prefix + context_id, fixedToolchain=True)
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

    def lakefile(self, plan):
        lock = plan["lake_manifest"]
        lines = [
            f'name = {json.dumps(lock["name"])}',
            f'defaultTargets = [{json.dumps(self.check_library)}]',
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
            (self.source_library, source_modules, plan["source_lean_options"]),
            (self.check_library, wrapper_modules, {}),
        ]:
            lines.extend(["", "[[lean_lib]]", f'name = "{library}"', "roots = []",
                          f"globs = {json.dumps(modules)}"])
            if options:
                # A quoted dotted TOML table key denotes one literal name component.
                lines.append(f"leanOptions = {json.dumps(list(options.items()))}")
        return "\n".join(lines) + "\n"

    def main(self):
        parser = argparse.ArgumentParser(description=self.description)
        commands = parser.add_subparsers(dest="command", required=True)
        commands.add_parser("list", help="list contexts and their independent checks")
        for action in ("plan", "stage"):
            sub = commands.add_parser(action)
            sub.add_argument("selectors", nargs="+", help="one context or one or more checks from the same context")
            if action == "stage":
                sub.add_argument("destination", type=Path, help="new directory for shared source links and one Lake build")
        args = parser.parse_args()
        contexts = read_json(self.directory / "endpoints.json")["contexts"]
        if args.command == "list":
            for name, context in contexts.items():
                print(name)
                for ep in context["endpoints"]:
                    print(f'  {ep["id"]}  {ep["declaration"]}')
            return
        plan = self.make_plan(contexts, args.selectors)
        if args.command == "plan":
            print(json.dumps(plan, indent=2))
        else:
            stage_workspace(self.repository, plan, args.destination, self.lakefile(plan))
            print(args.destination.resolve())
