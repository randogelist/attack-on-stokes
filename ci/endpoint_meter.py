#!/usr/bin/env python3
"""Show the native import replacement meter or update its published Markdown."""

import argparse
import csv
import graphlib
import json
from collections import defaultdict
import subprocess
import sys

from native_only import ActivePackage, REPO, endpoint_results

ENTRYPOINTS = (
    "MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.Main",
    "MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.ConditionalClosure",
    "StrongMeasuremanRegisteredTorus",
    "StrongMeasuremanResolvedFieldTail",
)


def rows(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def render(repo, lean=None):
    imports = repo / "endpoints/native-imports"
    package = ActivePackage(repo)
    graph = {name: set() for name in package.glob_modules()}
    external_callers = set()
    current = set()
    for row in rows(imports / "project-imports.tsv"):
        caller, dep, provider = row["importing_module"], row["imported_module"], row["provider"]
        local_deps = graph.setdefault(caller, set())
        if provider == "project":
            graph.setdefault(dep, set())
            local_deps.add(dep)
        elif provider != "toolchain":
            external_callers.add(caller)
            if provider == "mathlib":
                current.add((caller, dep))
    retired = {(r["caller"], r["retired_import"]) for r in rows(imports / "replacements.tsv")
               if r["mark"] == "!=!" and r["retired_import"].split(".")[0] == "Mathlib"}
    if current & retired:
        raise ValueError(f"an import counted as replaced is still present: {sorted(current & retired)}")

    current_names = {name for _, name in current}
    retired_names = {name for _, name in retired} - current_names
    candidates = set()
    for name in graphlib.TopologicalSorter(graph).static_order():
        if name not in external_callers and graph[name] <= candidates:
            candidates.add(name)
    register = json.loads((repo / "endpoints/MAJOR_MAJOR_SPINE.json").read_text())
    stages = {row["id"]: row["entrypoint"].removesuffix(".lean").replace("/", ".")
              for row in register["endpoints"]}
    declarations = {stages[row["id"]]: f"{register['namespace']}.{row['declaration']}"
                    for row in register["endpoints"]}
    supporting = [(row["id"], proof, proof["source"].removesuffix(".lean").replace("/", "."))
                  for row in register["endpoints"] if (proof := row.get("native_proof"))]
    for _, proof, module in supporting:
        declarations[module] = f"{register['namespace']}.{proof['declaration']}"
    builds = endpoint_results(sorted(candidates | set(ENTRYPOINTS) | set(declarations)),
                              package, lean, declarations=declarations)
    native_stages = sum(builds[name] for name in stages.values())
    native_modules = sum(builds[name] for name in candidates)
    native_entrypoints = sum(builds[name] for name in ENTRYPOINTS)
    tracks = [
        ("Direct Mathlib import sites", len(retired), len(current)),
        ("Distinct direct Mathlib import names", len(retired_names), len(current_names)),
        ("Active project modules building without external imports", native_modules, len(graph) - native_modules),
        ("Registered E0–E6 stages building without external imports", native_stages,
         len(stages) - native_stages),
        ("Published entrypoints building without external imports", native_entrypoints, len(ENTRYPOINTS) - native_entrypoints),
    ]
    lines = ["| Nativization | Closed | Open | Complete |", "| --- | ---: | ---: | ---: |"]
    for label, done, remaining in tracks:
        total = done + remaining
        percent = f"{100 * done / total:.1f}".removesuffix(".0") + "%" if total else "—"
        lines.append(f"| {label} | {done} | {remaining} | {percent} |")
    external = rows(imports / "external-imports.tsv")
    mathlib = sum(row["package"] == "mathlib" for row in external)
    lines += ["", f"The full dependency graph still includes **{mathlib:,} Mathlib modules** "
                  f"and **{len(external) - mathlib:,} modules from other external packages**."]
    meter = "\n".join(lines)
    by_module = defaultdict(list)
    for caller, name in sorted(retired):
        by_module[name].append(f"`!=!` `{caller}`")
    callers = defaultdict(set)
    for caller, name in current:
        callers[name].add(caller)
    index = [
        "# Mathlib import index", "", "## Nativization meter", "", meter, "",
        "A closed site is a reviewed replacement of one import in one project caller. "
        "A distinct import name closes when it has a verified replacement and no current direct callers. "
        "A project module or entrypoint closes when its full source closure builds in isolation with only the pinned Lean distribution.", "",
        "[Every transitive Mathlib import](endpoints/native-imports/mathlib-imports.tsv) · "
        "[Current callers by import](endpoints/native-imports/direct-external.tsv) · "
        "[Replacement proofs](endpoints/native-imports/README.md#verified-replacements)", "",
        "## Registered stages", "",
        "A stage closes after its public module builds in isolation and exports the registered "
        "declaration using only Lean’s standard axioms.", "",
        "| Stage | Declaration | Native build |", "| --- | --- | --- |",
        *[f"| [{row['id']} · {row['title']}]({row['entrypoint']}) | `{row['declaration']}` | "
          f"{'`!=!`' if builds[stages[row['id']]] else 'Open'} |" for row in register["endpoints"]],
        *[f"\n{stage} supporting proof [`{proof['declaration']}`]({proof['source']}) "
          f"{'builds in isolation `!=!`' if builds[module] else 'is open'}."
          for stage, proof, module in supporting],
        "", "## Direct Mathlib imports", "",
        "Each row gives the current number of project callers. Each `!=!` identifies a caller "
        "whose former import has a verified replacement.", "",
        "| Mathlib import | Current direct callers | Verified replacements by caller |",
        "| --- | ---: | --- |",
    ]
    for name in sorted(current_names | retired_names):
        replacements = ", ".join(by_module[name]) or "—"
        index.append(f"| `{name}` | {len(callers[name])} | {replacements} |")
    return meter, "\n".join(index) + "\n"


def refresh(repo, index, *, check):
    path = repo / "MATHLIB_IMPORTS.md"
    if not path.is_file() or path.read_text() != index:
        if check:
            raise ValueError(f"stale {path.name}; run python3 ci/endpoint_meter.py --write")
        path.write_text(index)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="fail if the published meter differs")
    mode.add_argument("--write", action="store_true", help="refresh the published meter")
    parser.add_argument("--lean", help="path to the pinned Lean executable")
    args = parser.parse_args()
    meter, index = render(REPO, args.lean)
    print(meter)
    if args.check or args.write:
        refresh(REPO, index, check=args.check)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
