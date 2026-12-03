"""Measure registered targets' local source closures or list selectors affected by an edit."""
import argparse
from functools import lru_cache
import json
from pathlib import Path
import tempfile

from workspace import PACKET, check_lean, read_register, run_lean


def source_modules(export, register):
    sources = {}
    packet = export / PACKET
    for root in register["source_root_by_lake_package"].values():
        directory = (export / root).resolve(strict=True)
        for file in directory.rglob("*.lean"):
            name = ".".join(file.relative_to(directory).with_suffix("").parts)
            if name in sources:
                raise ValueError(f"Ambiguous source for {name}: {sources[name]} and {file}")
            sources[name] = file
    for name in selectors(register):
        if name in sources:
            raise ValueError(f"Selector shadows project module {name}")
        sources[name] = (packet / Path(*name.split("."))).with_suffix(".lean").resolve(strict=True)
    return sources


def selectors(register):
    return [r["check_module"] for r in register["endpoints"]] + [
        "AHVRPNTChecks.PriorityBase", "AHVRPNTChecks"]


def import_graph(export, lean, sources):
    with tempfile.TemporaryDirectory() as temp:
        entries = Path(temp) / "sources.tsv"
        entries.write_text("".join(f"{n}\t{p}\n" for n, p in sources.items()))
        program = r"""import Lean
open Lean
run_cmd do
  for line in (← IO.FS.lines LIST) do
    let [name, path] := line.splitOn "\t" | throwError "bad source list"
    let (imports, _, messages) ← Elab.parseImports (← IO.FS.readFile path) (some path)
    if messages.hasErrors then throwError m!"Failed to parse imports in {path}"
    IO.println ("SOURCE " ++ String.intercalate " " (name :: imports.toList.map (fun i => i.module.toString)))
""".replace("LIST", json.dumps(str(entries), ensure_ascii=False))
        lines = run_lean(export, lean, program)
    graph = {}
    for line in lines:
        if line.startswith("SOURCE "):
            name, *imports = line.split()[1:]
            graph[name] = set(imports) & sources.keys()
    if graph.keys() != sources.keys():
        raise ValueError("Incomplete Lean import report")
    return graph


def closure(graph, start):
    reached = set()
    todo = [start]
    while todo:
        module = todo.pop()
        if module not in reached:
            reached.add(module)
            todo.extend(graph[module] - reached)
    return reached


@lru_cache(maxsize=None)
def line_count(path):
    return len(path.read_bytes().splitlines())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="workspace created by materialize.py")
    parser.add_argument("--lean", default="lean", help="pinned Lean executable")
    parser.add_argument("--affected", nargs="+", metavar="MODULE", help="list targets importing any named module")
    args = parser.parse_args()
    export = args.export.resolve(strict=True)
    check_lean(export, args.lean)
    register = read_register(export)
    sources = source_modules(export, register)
    edited = set(args.affected or [])
    unknown = edited - sources.keys()
    if unknown:
        parser.error("unknown module(s): " + ", ".join(sorted(unknown)))
    graph = import_graph(export, args.lean, sources)
    if not edited:
        print("target", "local_files", "local_lines", sep="\t")
    for module in selectors(register):
        reached = closure(graph, module)
        if not edited:
            print(module, len(reached), sum(line_count(sources[m]) for m in reached), sep="\t")
        elif edited & reached:
            print(module)


if __name__ == "__main__":
    main()
