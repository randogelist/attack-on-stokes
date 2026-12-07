#!/usr/bin/env python3
"""Queue and preassemble the current Lean source endpoints by Lake package."""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from contextlib import ExitStack
import csv
import json
from pathlib import Path
import posixpath
import re
import subprocess
import sys
import time
import tomllib

from copy_lean_closure import GitSources, REPO, assemble, module_file, relative_path, source_package


DEPENDENCY_LIBRARIES = {
    "Aesop", "Batteries", "Cli", "ImportGraph", "LeanSearchClient",
    "Mathlib", "Plausible", "ProofWidgets", "Qq",
}


def package_configs(sources):
    configs = {}
    for path in sorted(sources.files):
        folder, _, file = path.rpartition("/")
        if file not in {"lakefile.toml", "lakefile.lean"}:
            continue
        parts = folder.split("/")
        if any(part.lower() == "archive" or re.fullmatch(r"[a-f0-9]{40}", part) for part in parts):
            continue
        package = folder or "."
        if package not in configs or file == "lakefile.toml":
            configs[package] = path
    return configs


def descendants(sources, directory, root):
    root_path = module_file(root).removesuffix(".lean")
    prefix = sources.resolve(posixpath.join(directory, root_path)) + "/"
    return {root + "." + path[len(prefix):-5].replace("/", ".")
            for path in sources.files if path.startswith(prefix) and path.endswith(".lean")}


def registered_modules(package, config, sources):
    root = source_package("project", sources, package, config)
    config_text = sources.read(config).decode("utf-8-sig")
    modules = set()
    if config.endswith(".toml"):
        libraries = tomllib.loads(config_text).get("lean_lib", [])
        for lib, (directory, roots, globs) in zip(libraries, root.libraries, strict=True):
            if lib["name"] in DEPENDENCY_LIBRARIES:
                continue
            for glob in globs:
                if glob.endswith((".*", ".+")):
                    modules.update(descendants(sources, directory, glob[:-2]))
                    if glob.endswith(".*"):
                        modules.add(glob[:-2])
                else:
                    modules.add(glob)
            for name in roots:
                modules.update(descendants(sources, directory, name))
    else:
        for declaration in re.findall(r"(?m)^\s*lean_lib\s+(«[^»]+»|\w+)", config_text):
            name = declaration.removeprefix("«").removesuffix("»")
            if name in DEPENDENCY_LIBRARIES:
                continue
            if sources.contains(posixpath.join(package, module_file(name))):
                modules.add(name)
            modules.update(descendants(sources, package, name))
    return modules


def add_inventory_roots(packages, sources):
    for package, roots in packages.items():
        for filename, key in (("LOCAL_IMPORT_CLOSURE.json", "project_roots"),
                              ("EXTENDED_IMPORT_CLOSURE.json", "registered_spine_roots")):
            path = posixpath.join(package, filename)
            if sources.contains(path):
                roots.update(json.loads(sources.read(path)).get(key, []))
    callers = "endpoints/native-imports/project-imports.tsv"
    if "PriorityBase/CanonicalIdentities" in packages and sources.contains(callers):
        register = csv.DictReader(sources.read(callers).decode("utf-8-sig").splitlines(), delimiter="\t")
        packages["PriorityBase/CanonicalIdentities"].update(row["importing_module"] for row in register)
    prefix = "endpoints/native-imports/"
    for path in sources.files:
        filename = path.removeprefix(prefix)
        if filename == path or "/" in filename or not filename.endswith(".json"):
            continue
        record = json.loads(sources.read(path))
        package = record.get("package")
        if not isinstance(package, str) or package not in packages:
            continue
        roots = packages[package]
        for field in ("umbrella_import", "specific_import", "implementation_import"):
            if isinstance(record.get(field), str):
                roots.add(record[field])
        for field, value in record.items():
            if field.endswith("target") and isinstance(value, str) and value.startswith("+"):
                roots.add(value[1:].partition(":")[0])


def prepare_job(repo, revision, packages_dir, queue_dir, job, c_scanner, assets_dir):
    output = queue_dir / job["directory"]
    try:
        report = assemble(repo, revision, job["package"], packages_dir, job["roots"], output,
                          keep_going=True, c_scanner=c_scanner, assets_dir=assets_dir)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        return {
            "status": "blocked",
            "ready_roots": [],
            "blocked_roots": dict.fromkeys(job["roots"], str(error)),
            "package_error": str(error),
        }
    return report_result(report, job["directory"])


def report_result(report, directory):
    ready = report["ready_roots"]
    blocked = report["blocked_roots"]
    return {
        "status": "partial" if ready and blocked else "blocked" if blocked else "assembled",
        "ready_roots": ready,
        "blocked_roots": blocked,
        "source_modules": len(report["modules"]),
        "compile_time_inputs": len(report["compile_time_inputs"]),
        "manifest": directory + "/import-closure.json",
    }


def write_queue(path, queue):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(queue, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    for attempt in range(10):
        try:
            temp.replace(path)
            return
        except PermissionError:
            if attempt == 9:
                raise
            time.sleep(0.1)


def retry_jobs(output, queue):
    for job in queue["jobs"]:
        manifest = output / job["directory"] / "import-closure.json"
        if manifest.is_file():
            report = json.loads(manifest.read_bytes())
            if report["project_revision"] != queue["project_revision"] or report["roots"] != job["roots"]:
                raise ValueError(f"existing bundle does not match the queue: {manifest}")
            job.update(report_result(report, job["directory"]))
            job.pop("package_error", None)
            if job["status"] == "assembled":
                continue
        directory = job["directory"]
        for attempt in range(2, 100):
            if not (output / directory).exists():
                break
            directory = f"{job['directory']}-r{attempt}"
        yield job, job | {"directory": directory}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--packages", type=Path, action="append", default=[], help="directory with the pinned Git dependency repositories, repeatable")
    parser.add_argument("--exclude-package", action="append", default=[],
                        help="omit this repository-relative package from a new queue, repeatable")
    parser.add_argument("--out", type=Path, required=True, help="new directory for the queue and cutouts")
    parser.add_argument("--resume", action="store_true", help="recover an existing queue and retry incomplete packages")
    parser.add_argument("--c-scanner", type=Path, help="compiled optional C import scanner")
    parser.add_argument("--asset-inputs", type=Path, help="generated inputs by package, Git revision, and source path")
    parser.add_argument("--workers", type=int, default=1, choices=range(1, 13))
    args = parser.parse_args()
    output = args.out.absolute()
    if output.exists() and not args.resume:
        parser.error(f"output already exists: {output}")

    queue_path = output / "queue.json"
    if args.resume:
        if args.exclude_package:
            parser.error("choose excluded packages when creating the queue")
        queue = json.loads(queue_path.read_bytes())
        queue["workers"] = args.workers
        run_jobs(args, output, queue, list(retry_jobs(output, queue)))
        return

    with ExitStack() as stack:
        sources = GitSources(args.repo, args.ref, stack)
        configs = package_configs(sources)
        excluded = {relative_path(package.replace("\\", "/")) for package in args.exclude_package}
        unknown = excluded - configs.keys()
        if unknown:
            parser.error("unknown packages to exclude: " + ", ".join(sorted(unknown)))
        packages = {package: registered_modules(package, config, sources)
                    for package, config in configs.items() if package not in excluded}
        add_inventory_roots(packages, sources)
        revision = sources.revision
    jobs = []
    without_modules = []
    for package, names in sorted(packages.items()):
        if not names:
            without_modules.append(package)
            continue
        folder = f"{len(jobs) + 1:02d}-{Path(package).name or 'root'}"
        jobs.append({"package": package, "directory": folder, "roots": sorted(names), "status": "queued"})

    output.mkdir()
    queue = {
        "project_revision": revision,
        "scope": "Current tracked Lake packages and native-import inventories; archived and commit-named snapshot packages are outside discovery.",
        "excluded_packages": sorted(excluded),
        "packages_without_registered_modules": without_modules,
        "workers": args.workers,
        "jobs": jobs,
    }
    print(f"Queued {sum(len(job['roots']) for job in jobs)} module roots across {len(jobs)} packages.", flush=True)
    run_jobs(args, output, queue, [(job, job) for job in jobs])


def run_jobs(args, output, queue, jobs):
    queue_path = output / "queue.json"
    revision = queue["project_revision"]
    write_queue(queue_path, queue)
    with ProcessPoolExecutor(max_workers=args.workers) as executor:
        futures = {executor.submit(prepare_job, args.repo, revision, args.packages, output, attempt,
                                   args.c_scanner, args.asset_inputs): (job, attempt)
                   for job, attempt in jobs}
        for future in as_completed(futures):
            job, attempt = futures[future]
            result = future.result()
            if len(result["ready_roots"]) >= len(job.get("ready_roots", [])):
                job.pop("package_error", None)
                job.update(result)
                if "manifest" in result:
                    job["directory"] = attempt["directory"]
            write_queue(queue_path, queue)
            print(f"{job['status']}: {job['package']} ({len(job['ready_roots'])}/{len(job['roots'])} roots)", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
