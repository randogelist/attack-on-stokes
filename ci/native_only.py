#!/usr/bin/env python3
"""Check active CanonicalIdentities module closures using only the pinned Lean installation."""

import argparse
import csv
import graphlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib

PACKAGE = Path("PriorityBase/CanonicalIdentities")
REPO = Path(__file__).resolve().parents[1]
# Names shipped in the Lean binary distribution, including its command-line tools.
BUILTINS = {"Init", "Std", "Lean", "Lake", "Leanc", "LeanIR", "LeanChecker", "LakeMain"}


def module_path(name):
    parts = name.split(".")
    if any(not part or "/" in part or "\\" in part or part in {".", ".."} for part in parts):
        raise ValueError(f"invalid module name {name!r}")
    return Path(*parts)


def matches(glob, name):
    if glob.endswith((".*", ".+")):
        base = glob[:-2]
        return name.startswith(base + ".") or (glob.endswith(".*") and name == base)
    return name == glob


class ActivePackage:
    def __init__(self, repo: Path):
        self.repo = repo.resolve()
        package = self.repo / PACKAGE
        self.pin = (package / "lean-toolchain").read_text().strip()
        config = tomllib.loads((package / "lakefile.toml").read_text())
        self.libs = []
        for lib in config["lean_lib"]:
            directory = package / config.get("srcDir", ".") / lib.get("srcDir", ".")
            roots = lib.get("roots", [lib["name"]])
            globs = lib.get("globs", roots)
            # Lake.Config.LeanLibConfig.isBuildableModule also admits descendants of
            # roots which are themselves matched by the library's build globs.
            trees = [r for r in roots if any(matches(g, r) for g in globs)]
            self.libs.append((directory, trees, globs))

    def source(self, name: str) -> Path | None:
        relative = module_path(name).with_suffix(".lean")
        # Lake's Package.findModule? searches leanLibs in reverse declaration order.
        for directory, trees, globs in reversed(self.libs):
            if any(matches(g, name) for g in globs) or any(name.startswith(r + ".") for r in trees):
                path = (directory / relative).resolve()
                if not path.is_relative_to(self.repo):
                    raise ValueError(f"{name} source escapes the checkout: {path}")
                if not path.is_file():
                    raise ValueError(f"{name} registered with missing source: {path}")
                return path
        return None

    def glob_modules(self) -> list[str]:
        names = set()
        for directory, _, globs in self.libs:
            for glob in globs:
                if glob.endswith((".*", ".+")):
                    base = module_path(glob[:-2])
                    for path in (directory / base).rglob("*.lean"):
                        names.add(".".join(path.relative_to(directory).with_suffix("").parts))
                    if glob.endswith(".+"):
                        continue
                    glob = glob[:-2]
                names.add(glob)
        return sorted(names)


def isolated_env():
    # The binary supplies its own sysroot. No ambient Lean search path or setup.
    return {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_"))}


class UnregisteredImport(ValueError):
    def __init__(self, module: str, message: str):
        super().__init__(message)
        self.module = module


class ProjectSourceFailure(ValueError):
    """The pinned compiler diagnosed a source error."""


def read_headers(lean: Path, sources: list[Path]) -> dict[Path, list[str]]:
    """Read direct module imports (including implicit Init) using Lean's Lake header parser."""
    if not sources:
        return {}
    result = subprocess.run(
        [lean, "--deps-json", "--stdin"], input="".join(f"{p}\n" for p in sources),
        env=isolated_env(), capture_output=True, text=True, check=True,
    )
    rows = json.loads(result.stdout)["imports"]
    headers = {}
    for path, row in zip(sources, rows, strict=True):
        if row["errors"]:
            errors = row["errors"]
            if all(e.startswith(f"{path}:") for e in errors):
                raise ProjectSourceFailure("\n".join(errors))
            raise ValueError("\n".join(errors))
        headers[path] = list(dict.fromkeys(i["module"] for i in row["result"]["imports"]))
    return headers


def closure(root, package, lean, libdir):
    """Breadth-first search reports a short import chain to a rejected dependency."""
    if package.source(root) is None:
        raise ValueError(f"{root} is not registered in {PACKAGE}/lakefile.toml")
    parents = {root: None}
    frontier = [root]
    graph = {}
    while frontier:
        paths = {name: package.source(name) for name in frontier}
        headers = read_headers(lean, list(paths.values()))
        frontier = []
        for name, path in paths.items():
            graph[name] = []
            for dep in headers[path]:
                if package.source(dep) is None:
                    toolchain_file = (libdir / module_path(dep)).with_suffix(".olean")
                    if dep.partition(".")[0] in BUILTINS and toolchain_file.is_file():
                        continue
                    chain = [dep, name]
                    while (parent := parents[chain[-1]]) is not None:
                        chain.append(parent)
                    raise UnregisteredImport(
                        dep, f"{path.relative_to(package.repo)} imports {dep} outside the active package "
                        f"and pinned Lean distribution\n  {' -> '.join(reversed(chain))}"
                    )
                graph[name].append(dep)
                if dep not in parents:
                    parents[dep] = name
                    frontier.append(dep)
    return graph


def check(root, package, lean, libdir, scratch, compiled, *, quiet=False):
    graph = closure(root, package, lean, libdir)
    # Stage only source bytes, using actual module names even for Lake's symlinked sources.
    # This leaves repository .lake products and ambient LEAN_PATH out of elaboration.
    env = isolated_env() | {"LEAN_PATH": str(scratch)}
    for name in graphlib.TopologicalSorter(graph).static_order():
        if name in compiled:
            continue
        path = scratch / module_path(name).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(package.source(name), path)
        result = subprocess.run(
            [lean, f"--root={scratch}", "-o", path.with_suffix(".olean"), path],
            cwd=scratch, env=env, capture_output=quiet, text=True,
        )
        if result.returncode:
            source = package.source(name).relative_to(package.repo)
            message = f"Lean exited {result.returncode} compiling {source}"
            if quiet:
                # A launcher or OS error may also exit 1, without a Lean source diagnostic.
                diagnostics = (result.stdout + result.stderr).splitlines()
                if not any(line.startswith(f"{path}:") and ": error" in line for line in diagnostics):
                    raise ValueError("\n".join([message, *diagnostics]))
            if result.returncode == 1:
                raise ProjectSourceFailure(message)
            raise ValueError(message)
        if not path.with_suffix(".olean").is_file():
            raise ValueError(f"Lean succeeded without writing the compiled module for {name}")
        compiled.add(name)
    if not quiet:
        print(f"PASS {root}: {len(graph)} project module(s) rebuilt with pinned Lean", flush=True)


def pinned_compiler(package, lean=None):
    expected = package.pin.removeprefix("leanprover/lean4:v")
    # Prefer the pinned Leaner installation, also accept Lean on PATH elsewhere.
    installed = Path(f"/opt/lean/toolchains/lean-{expected}-linux/bin/lean")
    binary = lean or (str(installed) if installed.is_file() else shutil.which("lean"))
    if not binary:
        raise ValueError(f"could not locate {package.pin}; pass --lean PATH")
    lean = Path(binary).absolute()
    elan = lean.with_name("elan")
    if elan.is_file() and elan.samefile(lean):
        raise ValueError(f"{lean} is an elan proxy; pass --lean PATH to an installed compiler")
    env = isolated_env()
    version = subprocess.check_output([lean, "--short-version"], text=True, env=env).strip()
    if version != expected:
        raise ValueError(f"expected {package.pin}, found {lean} {version}")
    libdir = Path(subprocess.check_output([lean, "--print-libdir"], text=True, env=env).strip())
    if not (libdir / "Init.olean").is_file():
        raise ValueError(f"{lean} reported an incomplete Lean installation at {libdir}")
    return lean, version, libdir


def registered_external_modules(package):
    inventory = package.repo / "endpoints/native-imports/external-imports.tsv"
    with inventory.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        if "imported_module" not in (reader.fieldnames or ()):
            raise ValueError(f"missing imported_module column in {inventory}")
        return {row["imported_module"] for row in reader}


def audit_declaration(compiler, scratch, module, declaration):
    # A facade must export the registered proof in this same isolated environment.
    probe = f"""import {module}
import Lean
open Lean in
run_cmd do
  let axioms ← collectAxioms ``{declaration}
  for axiomName in axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains axiomName do
      throwError "unexpected proof axiom: {{axiomName}}"
"""
    result = subprocess.run([compiler, "--stdin"], input=probe, text=True, capture_output=True,
                            cwd=scratch, env=isolated_env() | {"LEAN_PATH": str(scratch)})
    if result.returncode:
        raise ValueError(f"{module} failed its isolated proof audit for {declaration}\n"
                         + result.stdout + result.stderr)


def endpoint_results(roots, package: ActivePackage, lean=None, *, declarations=None) -> dict[str, bool]:
    """Rebuild each root in isolation. Unrecognized imports and setup errors propagate."""
    compiler, _, libdir = pinned_compiler(package, lean)
    outcomes = {}
    external_modules = None
    with tempfile.TemporaryDirectory(prefix="lean-native-only-") as directory:
        compiled = set()
        for root in dict.fromkeys(roots):
            try:
                check(root, package, compiler, libdir, Path(directory), compiled, quiet=True)
            except UnregisteredImport as error:
                if external_modules is None:
                    external_modules = registered_external_modules(package)
                if error.module not in external_modules:
                    raise
                outcomes[root] = False
            except ProjectSourceFailure:
                outcomes[root] = False
            else:
                if declarations and root in declarations:
                    audit_declaration(compiler, directory, root, declarations[root])
                outcomes[root] = True
    return outcomes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+", help="registered module names")
    parser.add_argument("--repo", type=Path, default=REPO, help="checkout to check")
    parser.add_argument("--lean", help="path to the pinned lean executable")
    args = parser.parse_args()
    package = ActivePackage(args.repo)
    lean, version, libdir = pinned_compiler(package, args.lean)
    print(f"{PACKAGE} | Lean {version} | {libdir}", flush=True)
    failed = False
    with tempfile.TemporaryDirectory(prefix="lean-native-only-") as directory:
        compiled = set()
        for root in dict.fromkeys(args.modules):
            try:
                check(root, package, lean, libdir, Path(directory), compiled)
            except (ValueError, OSError, subprocess.CalledProcessError) as error:
                print(f"FAIL {root}: {error}", file=sys.stderr, flush=True)
                failed = True
    return int(failed)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
