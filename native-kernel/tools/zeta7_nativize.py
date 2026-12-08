#!/usr/bin/env python3
"""ZETA7 static native migration planner and pinned source-only bundler."""
import argparse
from collections import defaultdict, deque
from contextlib import ExitStack
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile
import tomllib

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "ci"))
from copy_lean_closure import (GitSources, source_package, copy_closure,
                              module_file, imports, tokens, BUILTINS, relative_path)

PKG = "selfcontained zeta 7"
FOUND = PKG + "/native-foundation"
VENDOR = "LeanCutout/NativeMathlib/MMSMFoundation"
PINS = "LeanCutout/NativeMathlib/Mathlib433/SOURCE_PINS.json"
ROOTS = ["SelfContainedZeta7", "Zeta7Spine"]
SERIES_ROOT = "Zeta7Spine.SeriesIsolation.Closure_uncompiled"
STANDARD_ROOT = "Zeta7Spine.SeriesIsolation.StandardAdapter_uncompiled"
IDENTIFICATION_ROOT = "Zeta7Spine.SeriesIsolation.Identification_uncompiled"
PROFILES = {
    "original": (ROOTS, "+SelfContainedZeta7:leanArts"),
    "series": ([SERIES_ROOT], "+" + SERIES_ROOT + ":leanArts"),
    "identification": ([IDENTIFICATION_ROOT], "+" + IDENTIFICATION_ROOT + ":leanArts"),
    "standard-adapter": ([STANDARD_ROOT], "+" + STANDARD_ROOT + ":leanArts"),
}
TACTIC_RECIPE = "native-kernel/zeta7-replacements-tactic-narrow_uncompiled.json"
ZETA_IMPORT = "Mathlib.NumberTheory.LSeries.RiemannZeta"
PROTECTED = {"SelfContainedZeta7", "SelfContainedZeta7.StrongConditionalClosure", "Zeta7Spine"}


def read_json(src, path):
    return json.loads(src.read(path).decode("utf-8-sig"))


def header(data):
    return imports(data.decode("utf-8-sig"))


class Overlay:
    def __init__(self, base, patches):
        self.base, self.patches, self.revision = base, patches, base.revision

    def contains(self, path):
        return path in self.patches or self.base.contains(path)

    def read(self, path):
        return self.patches[path] if path in self.patches else self.base.read(path)


def preflight(src, cfg):
    if cfg["schema"] != "zeta7-native-migration-v1" or cfg["package"] != PKG or cfg["roots"] != ROOTS:
        raise ValueError("unexpected frozen package config")
    for package in (PKG, FOUND, "native-kernel"):
        if src.read(package + "/lean-toolchain").decode().strip() != cfg["toolchain"]:
            raise ValueError(f"incompatible toolchain: {package}")
    pins = read_json(src, PINS)
    if pins["toolchain"] != cfg["toolchain"] or pins["revisions"]["mathlib"] != cfg["mathlib_pin"]:
        raise ValueError("foundation source pin mismatch")
    lock = read_json(src, PKG + "/lake-manifest.json")
    deps = lock["packages"]
    if (len(deps) != 1 or deps[0]["type"] != "path" or deps[0]["dir"] != "native-foundation"
            or deps[0]["name"] != "Zeta7NativeMathlib433"
            or read_json(src, FOUND + "/lake-manifest.json")["packages"]):
        raise ValueError("unexpected dependency lock")
    project = tomllib.loads(src.read(PKG + "/lakefile.toml").decode())
    foundation = tomllib.loads(src.read(FOUND + "/lakefile.toml").decode())
    if project.get("require") != [{"name": "Zeta7NativeMathlib433", "path": "native-foundation"}]:
        raise ValueError("unexpected package dependency")
    if foundation.get("require") or any(lib.get("srcDir") != "../../" + VENDOR for lib in foundation["lean_lib"]):
        raise ValueError("unexpected foundation layout")
    return pins


def overlay(repo, src, stack, recipe):
    patches, records = {}, []
    if not recipe:
        return Overlay(src, patches), records
    data = read_json(src, relative_path(recipe))
    if data["schema"] != "zeta7-native-replacement-v1":
        raise ValueError("unsupported replacement recipe")
    for row in data["replacements"]:
        module, ref, candidate = row["module"], row["reviewed_ref"], row["candidate_path"]
        if module in PROTECTED or not module.startswith("Zeta7Spine."):
            raise ValueError(f"protected or out-of-scope interface: {module}")
        path = PKG + "/" + module_file(module)
        if path in patches or not re.fullmatch(r"[0-9a-f]{40}", ref):
            raise ValueError(f"duplicate module or non-exact review ref: {module}")
        if (relative_path(candidate) != candidate or not candidate.startswith("native-kernel/candidates/")
                or not candidate.endswith("_uncompiled.lean") or not row["review_note"].strip()):
            raise ValueError(f"invalid candidate or missing review note: {module}")
        reviewed = GitSources(repo, ref, stack)
        if reviewed.revision != ref or src.read(path) != reviewed.read(path):
            raise ValueError(f"reviewed baseline differs from selected source: {module}")
        replacement = src.read(candidate)
        if replacement == src.read(path):
            raise ValueError(f"no-op replacement: {module}")
        flagged = {"axiom", "sorry", "sorryAx", "admit", "unsafe", "implemented_by", "extern"}.intersection(
            tokens(replacement.decode("utf-8-sig")))
        if flagged:
            raise ValueError(f"prohibited candidate tokens: {module}: {sorted(flagged)}")
        patches[path] = replacement
        records.append(dict(row, state="STAGED_NOT_ELABORATED"))
    return Overlay(src, patches), records


def plan(src, cfg, project, foundation, records, pins, profile="original"):
    roots, target = PROFILES[profile]
    pending = deque(roots)
    graph, paths, external, core = {}, {}, defaultdict(set), set()
    while pending:
        module = pending.popleft()
        if module in graph:
            continue
        path = project.module(module, module_file(module))
        if path is None or not project.sources.contains(path):
            raise ValueError(f"missing project source: {module}")
        paths[module] = path
        graph[module] = header(project.sources.read(path))
        for dep in graph[module]:
            if project.module(dep, module_file(dep)) is not None:
                pending.append(dep)
            elif dep.split(".")[0] in BUILTINS:
                core.add(dep)
            else:
                found = foundation.module(dep, module_file(dep))
                if found is None or not foundation.sources.contains(found):
                    raise ValueError(f"unresolved direct import: {module} -> {dep}")
                external[dep].add(module)

    local = {m: [d for d in ds if d in graph] for m, ds in graph.items()}
    order = list(TopologicalSorter(local).static_order())
    blockers, downstream = {}, defaultdict(set)
    for m in order:
        blockers[m] = {d for d in graph[m] if d in external}
        for d in local[m]:
            blockers[m].update(blockers[d])
            downstream[d].add(m)
    for m in reversed(order):
        for d in local[m]:
            downstream[d].update(downstream[m])
    donors = []
    for row in cfg["donors"]:
        direct = header(src.read(row["path"]))
        donors.append(dict(row, imports=direct, core_only_direct_imports=all(
            d.split(".")[0] in BUILTINS for d in direct)))
    work = []
    for m in order:
        direct = sorted(d for d in graph[m] if d in external)
        if direct:
            stages = sorted({s for d in direct for s in cfg["import_stages"].get(d, ["UNMAPPED"])})
            work.append({"module": m, "source": paths[m], "external_imports": direct,
                         "stages": stages, "downstream_modules": len(downstream[m]),
                         "donors": [r["path"] for r in donors if set(r["stages"]) & set(stages)]})
    work.sort(key=lambda r: (-r["downstream_modules"], r["module"]))
    return {"schema": "zeta7-native-plan-v1", "classification": "STATIC_ONLY_UNCOMPILED",
            "source_commit": src.revision, "toolchain": cfg["toolchain"], "foundation_pins": pins["revisions"],
            "roots": roots, "target": target, "profile": profile,
            "project_modules": len(graph), "core_frontier": sorted(core),
            "direct_external_names": len(external), "direct_external_sites": sum(map(len, external.values())),
            "mathlib_names": sum(m == "Mathlib" or m.startswith("Mathlib.") for m in external),
            "mathlib_sites": sum(len(v) for m, v in external.items() if m == "Mathlib" or m.startswith("Mathlib.")),
            "external_callers": {m: sorted(v) for m, v in sorted(external.items())},
            "unmapped_imports": sorted(set(external) - set(cfg["import_stages"])),
            "module_order": order, "module_imports": graph,
            "transitive_external_blockers": {m: sorted(v) for m, v in blockers.items()},
            "root_external_blockers": {m: sorted(blockers[m]) for m in roots},
            "replacement_worklist": work, "donors": donors, "staged_replacements": records,
            "reachable_staged_replacements": [r["module"] for r in records if r["module"] in graph],
            "unreachable_staged_replacements": [r["module"] for r in records if r["module"] not in graph],
            "strict_native_completion": False}


def write_new(root, path, data):
    dest = root / relative_path(path)
    dest.parent.mkdir(parents=True, exist_ok=True)
    with dest.open("xb") as stream:
        stream.write(data)


def dump_new(root, path, value):
    write_new(root, path, (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode())


def selected_lakefile(config, graph, profile):
    """For isolated roots, expose exactly the retained project modules as libraries.

    Keep the package name/options and dependency lock. Do not generate a
    phantom original root or default-build missing original source.
    """
    if profile == "original":
        return config
    expected = 'defaultTargets = ["SelfContainedZeta7"]'
    if config.count(expected) != 1:
        raise ValueError("unexpected original default target configuration")
    if config.count("[[lean_lib]]") != 2:
        raise ValueError("unexpected original project library declarations")
    before, _, _ = config.partition("[[lean_lib]]")
    grouped = defaultdict(list)
    for module, row in graph.items():
        if row["package"] == "project":
            grouped[module.split(".")[0]].append(module)
    if "Zeta7Spine" not in grouped or set(grouped) - {"Zeta7Spine", "SelfContainedZeta7", "Zeta7Native"}:
        raise ValueError("unexpected selected project libraries")
    # JSON string/array syntax here is also valid TOML basic string syntax.
    before = before.replace(expected, 'defaultTargets = ["Zeta7Spine"]', 1)
    for name, modules in sorted(grouped.items()):
        before += "\n[[lean_lib]]\nname = " + json.dumps(name) + "\n"
        before += "roots = " + json.dumps(sorted(modules)) + "\n"
        before += "globs = " + json.dumps(sorted(modules)) + "\n"
    return before


def bundle(src, project, foundation, report, out, c_scanner):
    out = out.absolute()
    if out.exists() or out.is_symlink() or not out.parent.is_dir():
        raise ValueError("output must be a new directory with existing parent")
    with tempfile.TemporaryDirectory(prefix=".zeta7-static-", dir=out.parent) as temp:
        flat, stage = Path(temp) / "flat", Path(temp) / "stage"
        flat.mkdir()
        stage.mkdir()
        roots = report["roots"]
        closure = copy_closure(project, [foundation], roots, flat, c_scanner=c_scanner)
        if closure["blocked_roots"] or closure["ready_roots"] != roots:
            raise ValueError("selected roots are blocked")
        graph = closure["modules"]
        profile = report["profile"]
        if profile == "series" and ZETA_IMPORT in graph:
            raise ValueError("series-only root still reaches RiemannZeta; isolation blocked")
        if profile in {"identification", "standard-adapter"} and ZETA_IMPORT not in graph:
            raise ValueError("standard identification dependency is missing")
        closure["profile"] = profile
        closure["target"] = report["target"]
        uses_kernel = any(m == "Zeta7Native" or m.startswith("Zeta7Native.") for m in graph)
        uses_foundation = any(r["package"] == "foundation" for r in graph.values())

        def destination(path, provider):
            if provider not in {"project", "foundation"}:
                raise ValueError(f"unknown provider: {provider}")
            return path if provider == "project" else "native-foundation/sources/" + path

        for m, row in graph.items():
            path = module_file(m)
            data = (flat / path).read_bytes()
            if data != project.sources.read(row["source"]):
                raise ValueError(f"source readback mismatch: {m}")
            write_new(stage, destination(path, row["package"]), data)
        for path, users in closure["compile_time_inputs"].items():
            for provider in {graph[m]["package"] for m in users}:
                write_new(stage, destination(path, provider), (flat / path).read_bytes())

        config = src.read(PKG + "/lakefile.toml").decode()
        lock = read_json(src, PKG + "/lake-manifest.json")
        if not uses_foundation:
            stanza = '[[require]]\nname = "Zeta7NativeMathlib433"\npath = "native-foundation"\n\n'
            if config.count(stanza) != 1:
                raise ValueError("exact dependency removal guard failed")
            config = config.replace(stanza, "", 1)
            lock["packages"] = []
        if uses_kernel and profile == "original":
            config += '\n[[lean_lib]]\nname = "Zeta7Native"\n'
        config = selected_lakefile(config, graph, profile)
        tomllib.loads(config)
        write_new(stage, "lakefile.toml", config.encode())
        dump_new(stage, "lake-manifest.json", lock)
        write_new(stage, "lean-toolchain", src.read(PKG + "/lean-toolchain"))
        if uses_foundation:
            config = src.read(FOUND + "/lakefile.toml").decode()
            original = 'srcDir = "../../' + VENDOR + '"'
            if config.count(original) != len(tomllib.loads(config)["lean_lib"]):
                raise ValueError("foundation path guard failed")
            config = config.replace(original, 'srcDir = "sources"')
            tomllib.loads(config)
            write_new(stage, "native-foundation/lakefile.toml", config.encode())
            for filename in ("lake-manifest.json", "lean-toolchain"):
                write_new(stage, "native-foundation/" + filename, src.read(FOUND + "/" + filename))
            for path in sorted(src.files):
                if path.startswith(VENDOR + "/licenses/"):
                    write_new(stage, "native-foundation/sources/" + path[len(VENDOR)+1:], src.read(path))
        for filename in ("README.md", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
                         "STRONG_CONDITIONAL_CLOSURE.md", "NATIVE_MIGRATION_AUDIT_uncompiled.md",
                         "NATIVE_IMPORT_REGISTER_uncompiled.json", "RE_ZETA7_KUMMER_SPECTRAL_CLOSURE_B-Tier.txt"):
            write_new(stage, "metadata/original/" + filename, src.read(PKG + "/" + filename))
        if profile != "original":
            write_new(stage, "metadata/SERIES_ISOLATION_uncompiled.md", src.read(PKG + "/SERIES_ISOLATION_uncompiled.md"))
            write_new(stage, "metadata/zeta7-series-graph_uncompiled.json", src.read("native-kernel/zeta7-series-graph_uncompiled.json"))
        write_new(stage, "metadata/SOURCE_PINS.json", src.read(PINS))
        for filename in ("LICENSE", "LICENSE.md", "LICENSE.txt", "NOTICE", "NOTICE.txt"):
            if src.contains(PKG + "/" + filename):
                write_new(stage, filename, src.read(PKG + "/" + filename))
        dump_new(stage, "import-closure.json", closure)
        dump_new(stage, "NATIVE_PLAN_uncompiled.json", report)
        # Exclusive destination; do not overwrite or delete an earlier output.
        out.mkdir()
        shutil.copytree(stage, out, dirs_exist_ok=True)
        for path in stage.rglob("*"):
            if path.is_file() and path.read_bytes() != (out / path.relative_to(stage)).read_bytes():
                raise ValueError(f"output readback mismatch: {path.relative_to(stage)}")
        write_new(out, "STATIC_BUNDLE_COMPLETE.txt",
                  b"STATIC_SOURCE_BUNDLE_COMPLETE; LEAN_NOT_RUN; NO_PROOF_EVIDENCE\n")
    return len(graph), len(closure["compile_time_inputs"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--recipe", help="tracked reviewed replacement JSON")
    parser.add_argument("--profile", choices=sorted(PROFILES), default="original",
                        help="select original, series-only, identification or full compatibility root")
    parser.add_argument("--out", type=Path, help="fresh source bundle directory; otherwise print plan")
    parser.add_argument("--require-core-only", action="store_true")
    parser.add_argument("--c-scanner", type=Path, help="optional precompiled ci/lean_import_header.c scanner")
    parser.add_argument("--discover-donors", action="store_true", help="scan registered project source roots for lexical declaration matches")
    args = parser.parse_args()
    with ExitStack() as stack:
        src = GitSources(args.repo, args.ref, stack)
        cfg = read_json(src, "native-kernel/zeta7-nativization.json")
        pins = preflight(src, cfg)
        recipe = args.recipe
        if recipe is None and args.profile != "original":
            recipe = TACTIC_RECIPE
        view, records = overlay(args.repo, src, stack, recipe)
        project = source_package("project", view, PKG, PKG + "/lakefile.toml")
        project.libraries.append(("native-kernel", ["Zeta7Native"], ["Zeta7Native"]))
        foundation = source_package("foundation", view, FOUND, FOUND + "/lakefile.toml")
        report = plan(src, cfg, project, foundation, records, pins, args.profile)
        if args.discover_donors:
            from zeta7_donor_index import discover
            report["declaration_donor_index"] = discover(src, project, report, cfg["donor_roots"])
        if args.require_core_only and report["direct_external_names"]:
            raise ValueError(f"core-only gate blocked: {report['direct_external_names']} external imports remain")
        if args.out:
            n, assets = bundle(src, project, foundation, report, args.out, args.c_scanner)
            print(f"STATIC_BUNDLE_COMPLETE: {n} modules, {assets} assets; Lean not run")
        else:
            print(json.dumps(report, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, TypeError, RuntimeError) as error:
        sys.exit(f"STATIC_NATIVIZATION_BLOCKED: {error}")
