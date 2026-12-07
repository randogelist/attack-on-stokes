#!/usr/bin/env python3
"""Copy the complete Lean source files reachable from one or more module roots."""

import argparse
from collections import defaultdict, deque
from contextlib import ExitStack
import ctypes
from dataclasses import dataclass
from functools import cache
from graphlib import TopologicalSorter
import json
from pathlib import Path
import posixpath
import re
import subprocess
import sys
import tempfile
import tomllib

from native_only import BUILTINS, matches


REPO = Path(__file__).resolve().parents[1]
IDENT = r"(?:[^\W\d][\w'!?]*|«[^»\r\n]+»)"
TOKEN = re.compile(
    r'--[^\n]*|/--|/-!|/-|r(?P<hashes>#+)"|"(?:\\.|[^"\\])*"|'
    + IDENT + r'|\S'
)
COMMENT_DELIMITER = re.compile(r"/-|-/")


def tokens(text, *, header=False):
    """Skip comments and keep strings out of the import/asset token stream."""
    end = 0
    while match := TOKEN.search(text, end):
        word = match[0]
        end = match.end()
        if header and word in {"/--", "/-!"}:
            yield word
            return
        if word in {"/-", "/--", "/-!"}:
            depth = 1
            while depth:
                delimiter = COMMENT_DELIMITER.search(text, end)
                if delimiter is None:
                    raise ValueError("unterminated block comment")
                end = delimiter.end()
                depth += 1 if delimiter[0] == "/-" else -1
        elif match["hashes"] is not None:
            terminator = '"' + match["hashes"]
            close = text.find(terminator, end)
            if close < 0:
                raise ValueError("unterminated raw string")
            end = close + len(terminator)
            yield text[match.start():end]
        elif not word.startswith("--"):
            yield word


def imported_names(stream):
    word = next(stream, None)
    if word == "module":
        word = next(stream, None)
    result = ["Init"]
    if word == "prelude":
        result.clear()
        word = next(stream, None)
    while word:
        if word == "public":
            word = next(stream, None)
        if word == "meta":
            word = next(stream, None)
        if word != "import":
            break
        word = next(stream, None)
        if word == "all":
            word = next(stream, None)
        parts = []
        while True:
            if word is None or not re.fullmatch(IDENT, word):
                raise ValueError("expected module name in import")
            parts.append(word)
            word = next(stream, None)
            if word != ".":
                break
            word = next(stream, None)
        result.append(".".join(parts))
    return result, word


def imports(text):
    result, boundary = imported_names(tokens(text, header=True))
    if boundary in {"/--", "/-!"}:
        try:
            including_late_imports, _ = imported_names(tokens(text))
        except ValueError:
            # The declaration body is outside the static header scan.
            pass
        else:
            if len(including_late_imports) > len(result):
                raise ValueError("import follows a documentation comment")
    return list(dict.fromkeys(result))


def header_reader(library=None):
    if library is None:
        return lambda source: imports(source.decode("utf-8-sig"))
    scan = ctypes.CDLL(str(library.resolve())).lean_scan_imports
    scan.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t]
    scan.restype = ctypes.c_ssize_t
    buffer = ctypes.create_string_buffer(4096)

    def read(source):
        nonlocal buffer
        size = scan(source, len(source), buffer, len(buffer))
        if size == -1 and len(source) + 5 > len(buffer):
            buffer = ctypes.create_string_buffer(len(source) + 5)
            size = scan(source, len(source), buffer, len(buffer))
        if size == -2:
            raise ValueError("import follows a documentation comment")
        if size < 0:
            return imports(source.decode("utf-8-sig"))
        return list(dict.fromkeys(ctypes.string_at(buffer, size).decode("ascii").splitlines()))

    return read


def relative_path(path):
    path = posixpath.normpath(path)
    if (path == ".." or path.startswith(("/", "../"))
            or any(c in path for c in ("\\", ":", "\0"))):
        raise ValueError(f"path escapes source tree: {path}")
    return path


def module_file(name):
    if not re.fullmatch(rf"{IDENT}(?:\.{IDENT})*", name):
        raise ValueError(f"invalid Lean module name: {name}")
    parts = [part.removeprefix("«").removesuffix("»") for part in re.findall(IDENT, name)]
    if any(part in (".", "..") or "/" in part for part in parts):
        raise ValueError(f"invalid path component in module name: {name}")
    return relative_path("/".join(parts) + ".lean")


def asset_paths(text):
    words = iter(tokens(text))
    word = next(words, None)
    while word is not None:
        if word not in {"include_str", "include_bytes"}:
            word = next(words, None)
            continue
        word = next(words, None)
        parts = []
        while True:
            if word is None or not word.startswith('"') or not word.endswith('"'):
                raise ValueError("expected a literal path after include_str or include_bytes")
            parts.append(json.loads(word))
            word = next(words, None)
            if word != "/":
                break
            word = next(words, None)
        if any(part.startswith("/") or "\\" in part or ":" in part for part in parts):
            raise ValueError(f"non-relative compile-time input: {parts}")
        yield "/".join(parts)


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args])


class GitSources:
    """Read pinned file bytes even if a checkout is sparse or at another revision."""

    def __init__(self, repo, revision, stack):
        if not repo.is_dir():
            raise ValueError(f"missing Git source checkout: {repo}")
        self.revision = git(repo, "rev-parse", "--verify", "--end-of-options", f"{revision}^{{commit}}").decode().strip()
        self.files = {}
        for record in git(repo, "ls-tree", "-r", "-z", self.revision).split(b"\0"):
            if record:
                fields, name = record.split(b"\t", 1)
                mode, kind, oid = fields.split()
                if kind == b"blob":
                    self.files[name.decode()] = (mode, oid)
        self.reader = stack.enter_context(subprocess.Popen(
            ["git", "-C", str(repo), "cat-file", "--batch"],
            stdin=subprocess.PIPE, stdout=subprocess.PIPE,
        ))
        stack.callback(self.reader.stdin.close)

    def blob(self, oid):
        self.reader.stdin.write(oid + b"\n")
        self.reader.stdin.flush()
        header = self.reader.stdout.readline().split()
        if len(header) != 3 or header[:2] != [oid, b"blob"]:
            raise ValueError(f"unreadable Git blob {oid.decode()}")
        size = int(header[2])
        data = self.reader.stdout.read(size)
        if len(data) != size or self.reader.stdout.read(1) != b"\n":
            raise ValueError(f"incomplete Git blob {oid.decode()}")
        return data

    @cache
    def resolve(self, path):
        path = relative_path(path)
        visited = set()
        while True:
            if path in visited:
                raise ValueError(f"source symlink cycle at {path}")
            visited.add(path)
            parts = path.split("/")
            for i in range(len(parts)):
                prefix = "/".join(parts[:i + 1])
                mode, oid = self.files.get(prefix, (None, None))
                if mode == b"120000":
                    target = self.blob(oid).decode()
                    if posixpath.isabs(target):
                        raise ValueError(f"absolute source symlink at {prefix}")
                    path = relative_path(posixpath.join(posixpath.dirname(prefix), target, *parts[i + 1:]))
                    break
            else:
                return path

    def contains(self, path):
        return self.resolve(path) in self.files

    def read(self, path):
        target = self.resolve(path)
        if target not in self.files:
            raise ValueError(f"{path} is missing from Git revision {self.revision}")
        return self.blob(self.files[target][1])


@dataclass
class SourcePackage:
    name: str
    sources: GitSources
    directory: str
    libraries: list[tuple[str, list[str], list[str]]] | None

    def module(self, name, file):
        if self.libraries is None:
            path = relative_path(posixpath.join(self.directory, file))
            return path if self.sources.contains(path) else None
        # Lake searches its registered libraries in reverse declaration order.
        for directory, roots, globs in reversed(self.libraries):
            if any(matches(glob, name) for glob in globs) or any(
                name.startswith(root + ".") for root in roots
            ):
                return relative_path(posixpath.join(directory, file))
        return None


def source_package(name, sources, directory, config_path):
    if not config_path.endswith(".toml"):
        return SourcePackage(name, sources, directory, None)
    config = tomllib.loads(sources.read(config_path).decode("utf-8-sig"))
    libraries = []
    for lib in config.get("lean_lib", []):
        src = relative_path(posixpath.join(directory, config.get("srcDir", "."), lib.get("srcDir", ".")))
        roots = lib.get("roots", [lib["name"]])
        globs = lib.get("globs", roots)
        roots = [root for root in roots if any(matches(glob, root) for glob in globs)]
        libraries.append((src, roots, globs))
    return SourcePackage(name, sources, directory, libraries)


def lake_config(sources, directory):
    for filename in ("lakefile.toml", "lakefile.lean"):
        path = posixpath.join(directory, filename)
        if sources.contains(path):
            return path
    raise ValueError(f"no Lake configuration found in {directory}")


def dependency_entries(sources, directory, config):
    manifest = posixpath.join(directory, "lake-manifest.json")
    if sources.contains(manifest):
        lock = json.loads(sources.read(manifest))
        return lock["packages"], lock.get("packagesDir", ".lake/packages"), True
    entries = []
    if config.endswith(".toml"):
        for requirement in tomllib.loads(sources.read(config).decode("utf-8-sig")).get("require", []):
            if "path" in requirement:
                entries.append(requirement | {"type": "path", "dir": requirement["path"]})
            elif re.fullmatch(r"[0-9a-f]{40}", requirement.get("rev", "")):
                entries.append(requirement | {"type": "git"})
            else:
                raise ValueError(f"no exact revision for {requirement['name']}; provide the Lake manifest")
    return entries, ".lake/packages", False


def dependency_checkout(directories, name, revision):
    locations = [path / name for path in directories if (path / name).is_dir()]
    for location in locations:
        if subprocess.run(["git", "-C", str(location), "cat-file", "-e", f"{revision}^{{commit}}"],
                          capture_output=True).returncode == 0:
            return location
    raise ValueError(f"pinned Git source {name}@{revision} is unavailable in {', '.join(map(str, directories))}")


def dependencies(repo, project, package, config, packages_dirs, stack):
    entries, package_path, flat = dependency_entries(project, package, config)
    directories = [*packages_dirs, repo / package / package_path]
    pending = deque((entry, project, package, flat) for entry in entries)
    result = []
    selected = {}
    while pending:
        entry, parent, directory, flat = pending.popleft()
        name = entry["name"]
        if relative_path(name) != name or "/" in name or name == ".":
            raise ValueError(f"invalid dependency package name: {name}")
        if entry["type"] == "git":
            src = relative_path(entry.get("subDir") or ".")
            binding = (entry["rev"], src)
        elif entry["type"] == "path":
            src = relative_path(posixpath.join(directory, entry["dir"]))
            binding = (parent.revision, src)
        else:
            raise ValueError(f"unknown source kind for {name}: {entry['type']}")
        if name in selected:
            if selected[name] != binding:
                raise ValueError(f"conflicting exact source pins for {name}: {selected[name]} and {binding}")
            continue
        selected[name] = binding
        sources = parent
        if entry["type"] == "git":
            location = dependency_checkout(directories, name, binding[0])
            sources = GitSources(location, binding[0], stack)
        config = (relative_path(posixpath.join(src, entry["configFile"]))
                  if "configFile" in entry else lake_config(sources, src))
        result.append(source_package(name, sources, src, config))
        if not flat:
            children, _, child_flat = dependency_entries(sources, src, config)
            pending.extend((child, sources, src, child_flat) for child in children)
    return result


def copy_closure(project, upstream, roots, output, *, keep_going=False, c_scanner=None, assets_dir=None):
    read_header = header_reader(c_scanner)
    assets_dir = assets_dir.resolve() if assets_dir else None
    manifest = {}
    assets = {}
    provided = {}
    frontier = set()
    failures = {}
    copied = {}
    directories = {output}
    used_packages = {}
    parents = {root: None for root in roots}
    todo = deque(roots)

    def import_chain(name):
        chain = []
        while name is not None:
            chain.append(name)
            name = parents[name]
        return " -> ".join(reversed(chain))

    def copy_bytes(path, data):
        target = output / path
        if target in copied:
            if copied[target] != path or target.read_bytes() != data:
                raise ValueError(f"two source inputs need different contents at {path}")
            return
        if target.parent not in directories:
            target.parent.mkdir(parents=True, exist_ok=True)
            directories.add(target.parent)
        target.write_bytes(data)
        copied[target] = path

    while todo:
        name = todo.popleft()
        try:
            target = module_file(name)
            path = project.module(name, target)
            if path is not None:
                provider = project
            elif name.partition(".")[0] in BUILTINS:
                frontier.add(name)
                continue
            else:
                candidates = [
                    (pkg, candidate) for pkg in upstream
                    if (candidate := pkg.module(name, target)) is not None
                ]
                if len(candidates) != 1:
                    labels = ", ".join(pkg.name for pkg, _ in candidates)
                    raise ValueError(f"expected one dependency source for {name}, found {labels or 'none'}")
                provider, path = candidates[0]
                used_packages[provider.name] = provider
            data = provider.sources.read(path)
            direct = read_header(data)
            inputs = {}
            if b"include_str" in data or b"include_bytes" in data:
                for raw in dict.fromkeys(asset_paths(data.decode("utf-8-sig"))):
                    original = relative_path(posixpath.join(posixpath.dirname(path), raw))
                    target_asset = relative_path(posixpath.join(posixpath.dirname(target), raw))
                    supplied = f"{provider.name}/{provider.sources.revision}/{original}"
                    if assets_dir and not provider.sources.contains(original):
                        local = (assets_dir / supplied).resolve()
                        if local.is_relative_to(assets_dir) and local.is_file():
                            inputs[target_asset] = local.read_bytes()
                            provided[target_asset] = supplied
                            continue
                    inputs[target_asset] = provider.sources.read(original)
            copy_bytes(target, data)
            for asset, content in inputs.items():
                copy_bytes(asset, content)
                assets.setdefault(asset, []).append(name)
            manifest[name] = {"package": provider.name, "source": path, "imports": direct}
            for dependency in direct:
                if dependency not in parents:
                    parents[dependency] = name
                    todo.append(dependency)
        except (OSError, ValueError) as error:
            if not keep_going:
                raise ValueError(f"{import_chain(name)}: {error}") from error
            failures[name] = str(error)

    ready_roots = roots
    blocked_roots = {}
    if failures:
        callers = defaultdict(list)
        for module, row in manifest.items():
            for dependency in row["imports"]:
                callers[dependency].append(module)
        blocked_by = dict.fromkeys(failures)
        todo = deque(failures)
        while todo:
            blocked = todo.popleft()
            for caller in callers[blocked]:
                if caller not in blocked_by:
                    blocked_by[caller] = blocked
                    todo.append(caller)

        ready_roots = [root for root in roots if root not in blocked_by]
        for root in roots:
            if root in blocked_by:
                chain = [root]
                while dependency := blocked_by[chain[-1]]:
                    chain.append(dependency)
                blocked_roots[root] = f"{' -> '.join(chain)}: {failures[chain[-1]]}"

        live = set(ready_roots)
        todo = deque(ready_roots)
        while todo:
            for dependency in manifest.get(todo.popleft(), {}).get("imports", ()):
                if dependency not in live:
                    live.add(dependency)
                    todo.append(dependency)
        manifest = {module: row for module, row in manifest.items() if module in live}
        frontier.intersection_update(live)
        assets = {path: [user for user in users if user in live]
                  for path, users in assets.items() if any(user in live for user in users)}
        keep = {module_file(module) for module in manifest} | assets.keys()
        for target, path in copied.items():
            if path not in keep:
                target.unlink()
        used = {row["package"] for row in manifest.values()}
        used_packages = {name: provider for name, provider in used_packages.items() if name in used}

    for provider in [project, *used_packages.values()]:
        for filename in ("LICENSE", "LICENSE.md", "LICENSE.txt", "NOTICE", "NOTICE.txt"):
            path = relative_path(posixpath.join(provider.directory, filename))
            if provider.sources.contains(path):
                copy_bytes(f"licenses/{provider.name}/{filename}", provider.sources.read(path))

    graph = {name: row["imports"] for name, row in manifest.items()}
    build_order = [module for module in TopologicalSorter(graph).static_order() if module in graph]
    return {
        "roots": roots,
        "ready_roots": ready_roots,
        "blocked_roots": blocked_roots,
        "package": project.directory,
        "project_revision": project.sources.revision,
        "dependency_revisions": {name: pkg.sources.revision for name, pkg in sorted(used_packages.items())},
        "toolchain_frontier": sorted(frontier),
        "modules": manifest,
        "compile_time_inputs": assets,
        "provided_inputs": {path: provided[path] for path in assets if path in provided},
        "dependency_order": build_order,
    }


def assemble(repo, revision, package, packages_dirs, roots, destination, *, keep_going=False,
             c_scanner=None, assets_dir=None):
    roots = list(dict.fromkeys(roots))
    package = relative_path(package.replace("\\", "/"))
    destination = destination.absolute()
    if destination.exists() or destination.is_symlink():
        raise ValueError(f"output already exists: {destination}")

    with ExitStack() as stack:
        sources = GitSources(repo, revision, stack)
        config = lake_config(sources, package)
        project = source_package("project", sources, package, config)
        upstream = dependencies(repo, sources, package, config, packages_dirs, stack)
        with tempfile.TemporaryDirectory(prefix=".lean-cutout-", dir=destination.parent) as temp:
            stage = Path(temp) / "sources"
            stage.mkdir()
            report = copy_closure(project, upstream, roots, stage, keep_going=keep_going,
                                  c_scanner=c_scanner, assets_dir=assets_dir)
            directory = package
            while directory != "." and not sources.contains(posixpath.join(directory, "lean-toolchain")):
                directory = posixpath.dirname(directory) or "."
            pin = sources.read(posixpath.join(directory, "lean-toolchain"))
            report["toolchain"] = pin.decode("utf-8-sig").strip()
            with (stage / "lean-toolchain").open("xb") as stream:
                stream.write(pin)
            with (stage / "import-closure.json").open("x", encoding="utf-8", newline="\n") as stream:
                json.dump(report, stream, ensure_ascii=False, indent=2)
                stream.write("\n")
            stage.rename(destination)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+", help="Lean module names for the endpoints")
    parser.add_argument("--repo", default=REPO, type=Path, help="project Git checkout")
    parser.add_argument("--package", required=True, help="directory of the Lake package relative to the repository")
    parser.add_argument("--packages", type=Path, action="append", default=[], help="local copies of pinned Git dependencies, repeatable")
    parser.add_argument("--ref", default="HEAD", help="project Git revision to copy")
    parser.add_argument("--keep-going", action="store_true", help="copy complete roots and record blocked roots")
    parser.add_argument("--c-scanner", type=Path, help="compiled optional C import scanner")
    parser.add_argument("--asset-inputs", type=Path, help="generated inputs by package, Git revision, and source path")
    parser.add_argument("--out", required=True, type=Path, help="new directory for the assembled sources")
    args = parser.parse_args()
    report = assemble(args.repo, args.ref, args.package, args.packages, args.modules, args.out,
                      keep_going=args.keep_going, c_scanner=args.c_scanner, assets_dir=args.asset_inputs)
    print(f"Copied {len(report['modules'])} Lean modules and {len(report['compile_time_inputs'])} compile-time inputs to {args.out.absolute()}")
    if report["blocked_roots"]:
        print(f"Blocked roots: {len(report['blocked_roots'])}; see import-closure.json")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
