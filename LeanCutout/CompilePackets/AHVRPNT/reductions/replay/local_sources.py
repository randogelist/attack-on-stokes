"""Locate the exact project sources recorded in native Lake module setups."""
from functools import lru_cache
import json
import os
import re
import shutil
import subprocess
from pathlib import Path
import tomllib


def pinned_toolchain(packet):
    """Locate lean and lake together and check the package's Lean version."""
    pin = (packet / "lean-toolchain").read_text().strip()
    version = pin.removeprefix("leanprover/lean4:v")
    override = os.environ.get("AHVRPNT_TOOLCHAIN_BIN")
    if override:
        candidates = [Path(override).expanduser().absolute()]
    else:
        lean = shutil.which("lean")
        candidates = [Path(lean).absolute().parent] if lean else []
        candidates.append(Path("/opt/lean/toolchains") / f"lean-{version}-linux" / "bin")
    for directory in candidates:
        if not all(os.access(directory / name, os.X_OK) for name in ("lean", "lake")):
            continue
        result = subprocess.run([directory / "lean", "--version"], cwd=packet,
                                text=True, capture_output=True)
        match = re.search(r"Lean \(version ([^, )]+)", result.stdout)
        if result.returncode == 0 and match and match.group(1) == version:
            return directory
    raise SystemExit(f"Cannot find {pin}. Set AHVRPNT_TOOLCHAIN_BIN to its bin directory.")


class LocalSources:
    def __init__(self, root):
        self.packet = root / "LeanCutout/CompilePackets/AHVRPNT"
        self.packages = [self.packet, *sorted(p.parent for p in
                         self.packet.glob("packages/*/lakefile.toml"))]
        self.foundation = (self.packet / ".lake/packages").resolve(strict=True)
        self.source_dirs = {}
        for package in self.packages:
            config = tomllib.loads((package / "lakefile.toml").read_text())
            self.source_dirs[package] = {
                (package / lib.get("srcDir", config.get("srcDir", "."))).resolve()
                for lib in config["lean_lib"]
            }

    def modules(self):
        found = {}
        for directory in {d for dirs in self.source_dirs.values() for d in dirs}:
            for current, dirs, names in os.walk(directory):
                dirs[:] = [d for d in dirs if d not in {".lake", ".git", "packages"}]
                for filename in names:
                    if not filename.endswith(".lean"):
                        continue
                    path = Path(current) / filename
                    module = ".".join(path.relative_to(directory).with_suffix("").parts)
                    if module in found and found[module] != path:
                        raise ValueError(f"duplicate module {module}: {found[module]} and {path}")
                    found[module] = path
        return found

    @lru_cache(maxsize=None)
    def source(self, module, package):
        relative = Path(*module.split(".")).with_suffix(".lean")
        hits = [d / relative for d in self.source_dirs[package] if (d / relative).is_file()]
        if len(hits) != 1:
            raise ValueError(f"{module} has {len(hits)} matching sources in {package}")
        return hits[0]

    @lru_cache(maxsize=None)
    def artifact_source(self, module, artifact):
        obj = Path(artifact)
        if obj.is_relative_to(self.foundation) or obj.is_relative_to(self.packet / ".lake/packages"):
            return None
        owners = [p for p in self.packages if obj.is_relative_to(p / ".lake/build/lib/lean")]
        if len(owners) != 1:
            raise ValueError(f"unrecognized artifact for {module}: {obj}")
        return self.source(module, owners[0])

    @lru_cache(maxsize=None)
    def local_artifact(self, recorded):
        obj = Path(recorded)
        if obj.is_relative_to(self.foundation) or obj.is_relative_to(self.packet):
            return recorded
        marker = "/LeanCutout/CompilePackets/AHVRPNT/"
        _, sep, suffix = recorded.partition(marker)
        if sep:
            # Copied, unchanged Lake setups may retain the original absolute path.
            candidate = self.packet / suffix
            old_hash = Path(str(obj) + ".hash")
            new_hash = Path(str(candidate) + ".hash")
            if candidate.is_file() and old_hash.is_file() and new_hash.is_file():
                if old_hash.read_bytes() == new_hash.read_bytes():
                    return str(candidate)
        raise ValueError(f"unable to match relocated artifact {recorded}")

    def artifacts(self, module):
        stem = Path(*module.split(".")).with_suffix(".setup.json")
        owners = [p for p in self.packages if (p / ".lake/build/ir" / stem).is_file()]
        if len(owners) != 1:
            raise ValueError(f"{module} has {len(owners)} matching local Lake setups")
        owner, = owners
        imports = json.loads((owner / ".lake/build/ir" / stem).read_text())["importArts"]
        objects = {name: self.local_artifact(next(a for group in groups for a in group if a.endswith(".olean")))
                   for name, groups in imports.items()}
        return owner, objects

    def files(self, module, owner, objects):
        sources = {self.source(module, owner)}
        for name, obj in objects.items():
            src = self.artifact_source(name, obj)
            if src:
                sources.add(src)
        return sources


def closure(graph, root):
    seen = set()
    todo = [root]
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(graph[n] - seen)
    return seen

def parse_sources(paths, temp):
    source_list = temp / "sources.tsv"
    source_list.write_text("".join(n + "\t" + str(p) + "\n" for n, p in paths.items()))
    program = """import Lean
open Lean
run_cmd do
  for line in (← IO.FS.lines LIST) do
    let [name, path] := line.splitOn "\t" | throwError "bad source list"
    let (imports, _, messages) ← Elab.parseImports (← IO.FS.readFile path) (some path)
    if messages.hasErrors then throwError m!"Failed to parse imports in {path}"
    IO.println (String.intercalate " " (name :: imports.toList.map (fun i => i.module.toString)))
""".replace("LIST", json.dumps(str(source_list)))
    packet = Path(__file__).resolve().parent / "LeanCutout/CompilePackets/AHVRPNT"
    result = subprocess.run([pinned_toolchain(packet) / "lean", "--stdin"], cwd=packet,
                            input=program, text=True, capture_output=True)
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    raw = [line.split() for line in result.stdout.splitlines()]
    graph = {n: set(imports) & paths.keys() for n, *imports in raw}
    if set(graph) != set(paths):
        raise ValueError("Incomplete Lean import report")
    return graph
