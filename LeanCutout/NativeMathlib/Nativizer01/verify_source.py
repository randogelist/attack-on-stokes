#!/usr/bin/env python3
"""Static import/source inventory check only. Never invokes Lean or Lake."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent
M = json.loads((ROOT / "MANIFEST.json").read_text(encoding="utf-8"))
MODS = M["modules"]

def is_mathlib(name):
    return name == "Mathlib" or name.startswith("Mathlib.")

def imports(source):
    depth = 0
    out = []
    for raw in source.split("\n"):
        line = []
        i = 0
        while i < len(raw):
            pair = raw[i:i+2]
            if pair == "/-":
                depth += 1
                i += 2
                continue
            if depth:
                if pair == "-/":
                    depth -= 1
                    i += 2
                    continue
                i += 1
                continue
            if pair == "--":
                break
            line.append(raw[i])
            i += 1
        line = "".join(line).strip()
        if not line or line in ("module", "prelude"):
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)", line)
        if not match:
            break
        for name in match.group(1).split():
            if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", name):
                raise ValueError(f"Unrecognized import: {name}")
            out.append(name)
    return set(out)

def check():
    actual = {".".join(p.relative_to(ROOT).with_suffix("").parts)
              for p in (ROOT / "Mathlib").rglob("*.lean")}
    if actual != set(MODS):
        raise ValueError(f"Source inventory mismatch: missing={set(MODS)-actual}, extra={actual-set(MODS)}")
    total = 0
    external = set()
    for module, record in MODS.items():
        p = ROOT.joinpath(*module.split(".")).with_suffix(".lean")
        source = p.read_text(encoding="utf-8-sig")
        count = len(source.split("\n")) - int(source.endswith("\n"))
        if count != record["lines"]:
            raise ValueError(f"Line count mismatch: {module}")
        deps = imports(source)
        if deps != set(record["imports"]):
            raise ValueError(f"Import mismatch: {module}: {deps ^ set(record['imports'])}")
        missing = {d for d in deps if is_mathlib(d) and d not in MODS}
        if missing:
            raise ValueError(f"Missing Mathlib imports: {module}: {missing}")
        external.update(d for d in deps if not is_mathlib(d))
        total += count
    seen = set()
    visiting = set()
    def visit(module):
        if module in visiting:
            raise ValueError(f"Import cycle: {module}")
        if module in seen:
            return
        visiting.add(module)
        for dep in MODS[module]["imports"]:
            if is_mathlib(dep):
                visit(dep)
        visiting.remove(module)
        seen.add(module)
    visit("Mathlib.Data.Real.Basic")
    if (seen != actual or len(actual) != M["module_count"]
            or total != M["source_lines"] or external != set(M["external_imports"])):
        raise ValueError("Reachability or summary mismatch")
    print(f"STATIC_SOURCE_GRAPH_OK: {len(actual)} modules, {total} source lines, {len(external)} external imports")
    print("NO_COMPILER_EVIDENCE")

if __name__ == "__main__":
    check()
