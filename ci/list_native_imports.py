#!/usr/bin/env python3
"""List the direct project imports and the transitive external imports for CanonicalIdentities."""

import argparse
import csv
from collections import defaultdict
from functools import cache
import hashlib
import io
import json
from pathlib import Path
import shutil
import subprocess
import sys

import endpoint_meter
from native_only import ActivePackage, BUILTINS, PACKAGE, module_path, read_headers


REPO = Path(__file__).resolve().parents[1]


def rows_as_tsv(header, rows):
    stream = io.StringIO()
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(header)
    writer.writerows(rows)
    return stream.getvalue()


def inventory(repo, packages, lean):
    active = ActivePackage(repo)
    version = subprocess.check_output([lean, "--short-version"], text=True).strip()
    if active.pin != f"leanprover/lean4:v{version}":
        raise ValueError(f"{active.pin} required, found Lean {version}")
    libdir = Path(subprocess.check_output([lean, "--print-libdir"], text=True).strip())
    pinned = json.loads((repo / PACKAGE / "lake-manifest.json").read_text())["packages"]
    directories = {p["name"]: packages / p["name"] for p in pinned}
    source_blobs = {}
    for p in pinned:
        directory = directories[p["name"]]
        revision = subprocess.check_output(["git", "-C", directory, "rev-parse", "HEAD"], text=True).strip()
        if revision != p["rev"]:
            raise ValueError(f"{p['name']} is at {revision}, expected {p['rev']}")

        tree = subprocess.check_output(["git", "-C", directory, "ls-tree", "-r", "-z", "HEAD"])
        for entry in tree.split(b"\0"):
            if not entry.endswith(b".lean"):
                continue
            metadata, filename = entry.split(b"\t", 1)
            source_blobs[directory / filename.decode()] = metadata.split()[2].decode()

    @cache
    def locate(name):
        relative = module_path(name)
        project = active.source(name)
        if project is not None:
            return "project", project
        if name.split(".")[0] in BUILTINS and (libdir / relative).with_suffix(".olean").is_file():
            return "toolchain", None
        candidates = [(pkg, (path / relative).with_suffix(".lean")) for pkg, path in directories.items()]
        matches = [(pkg, path) for pkg, path in candidates if path.is_file()]
        if len(matches) != 1:
            raise ValueError(f"expected one pinned source for {name}, found {matches}")
        pkg, path = matches[0]
        expected = source_blobs.get(path)
        if expected is None:
            raise ValueError(f"{path} does not belong to the pinned {pkg} source tree")
        data = path.read_bytes()
        digest = hashlib.sha1() if len(expected) == 40 else hashlib.sha256()
        digest.update(f"blob {len(data)}\0".encode())
        digest.update(data)
        if digest.hexdigest() != expected:
            raise ValueError(f"{path} differs from its pinned Git blob {expected}")
        return pkg, path

    frontier = set(active.glob_modules())
    seen = set(frontier)
    edges = []
    external = set()
    project_importers = defaultdict(set)
    while frontier:
        paths = {name: locate(name)[1] for name in sorted(frontier)}
        # Batch to keep the compiler's JSON output bounded for large foundation imports.
        ordered = list(paths.values())
        headers = {}
        for i in range(0, len(ordered), 128):
            headers.update(read_headers(lean, ordered[i:i + 128]))
        frontier = set()
        for name, path in paths.items():
            provider = locate(name)[0]
            for dep in headers[path]:
                dep_provider, _ = locate(dep)
                if provider == "project":
                    edges.append((name, dep, dep_provider))
                    project_importers[dep].add(name)
                if dep_provider == "toolchain":
                    continue
                if dep_provider != "project":
                    external.add((dep_provider, dep))
                if dep not in seen:
                    seen.add(dep)
                    frontier.add(dep)
    marks = defaultdict(list)
    register = repo / "endpoints/native-imports/replacements.tsv"
    with register.open(newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            caller, old = row["caller"], row["retired_import"]
            if row["mark"] != "!=!" or caller not in seen or active.source(caller) is None:
                raise ValueError(f"invalid replacement for {caller} in {register}")
            if caller in project_importers.get(old, ()):
                raise ValueError(f"marked import still present: {caller} -> {old}")
            if caller in marks[old]:
                raise ValueError(f"duplicate replacement: {caller} -> {old}")
            marks[old].append(caller)

    def marked_callers(name):
        return ", ".join(f"!=! {caller}" for caller in sorted(marks[name])) or "-"

    return {
        "mathlib-imports.tsv": rows_as_tsv(
            ("imported_module", "direct_project_importers", "replaced_at"),
            ((name, len(project_importers.get(name, ())), marked_callers(name))
             for pkg, name in sorted(external) if pkg == "mathlib")),
        "direct-external.tsv": rows_as_tsv(
            ("package", "imported_module", "importing_project_modules", "replaced_at"),
            ((pkg, name, ", ".join(sorted(project_importers[name])), marked_callers(name))
             for pkg, name in sorted(external) if name in project_importers)),
        "project-imports.tsv": rows_as_tsv(
            ("importing_module", "imported_module", "provider"), sorted(edges)),
        "external-imports.tsv": rows_as_tsv(
            ("status", "package", "imported_module", "direct_project_importers", "replaced_at"),
            (("open", pkg, name, len(project_importers.get(name, ())), marked_callers(name))
             for pkg, name in sorted(external))),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="the Lean executable matching the active package pin")
    parser.add_argument("--packages", type=Path, default=REPO / PACKAGE / ".lake/packages",
                        help="directory containing the manifest's pinned dependency checkouts")
    parser.add_argument("--check", action="store_true", help="fail if the checked-in lists differ")
    args = parser.parse_args()
    output = REPO / "endpoints/native-imports"
    for filename, contents in inventory(REPO, args.packages, args.lean).items():
        path = output / filename
        if args.check:
            if path.read_text() != contents:
                raise ValueError(f"outdated import list: {path}")
        else:
            path.write_text(contents)
        print(f"{filename}: {len(contents.splitlines()) - 1} rows")
    meter, index = endpoint_meter.render(REPO, shutil.which(args.lean) or args.lean)
    endpoint_meter.refresh(REPO, index, check=args.check)
    print(meter)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
