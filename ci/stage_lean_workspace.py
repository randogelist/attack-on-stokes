#!/usr/bin/env python3
"""Stage queued Lean cutouts in an isolated checkout with their original Lake layout."""

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
from contextlib import ExitStack
import json
import os
from pathlib import Path
import posixpath
import shutil
import subprocess
import sys
import tempfile
import tomllib

from copy_lean_closure import (
    GitSources, REPO, dependency_checkout, dependency_entries, lake_config,
    module_file, relative_path,
)


def git(*args):
    result = subprocess.run(["git", *map(str, args)], capture_output=True)
    if result.returncode:
        raise ValueError(result.stderr.decode(errors="replace").strip())
    return result.stdout


def filesystem_path(path):
    if os.name != "nt":
        return path
    name = str(path.absolute())
    if name.startswith("\\\\?\\"):
        return Path(name)
    if name.startswith("\\\\"):
        return Path("\\\\?\\UNC\\" + name[2:])
    return Path("\\\\?\\" + name)


def checkout(source, revision, target):
    target.parent.mkdir(parents=True, exist_ok=True)
    git("clone", "--quiet", "--local", "--no-checkout", "--no-tags", source, target)
    git("-C", target, "config", "core.autocrlf", "false")
    if os.name == "nt":
        git("-C", target, "config", "core.longpaths", "true")
    git("-C", target, "checkout", "--quiet", "--detach", revision)
    if git("-C", target, "rev-parse", "HEAD").decode().strip() != revision:
        raise ValueError(f"{target} failed to check out {revision}")


def restore_directory_links(workspace, sources):
    restored = []
    for path, (mode, _) in sources.files.items():
        link = workspace / path
        if mode != b"120000" or link.is_symlink():
            continue
        target = workspace / sources.resolve(path)
        if os.name != "nt" or not target.is_dir():
            raise ValueError(f"cannot materialize source link {path}")
        # A Git for Windows checkout can store directory symlinks as text when
        # Developer Mode is unavailable. Recreate the same directory lookup.
        link.unlink()
        env = os.environ | {"LEAN_CUTOUT_LINK": str(link), "LEAN_CUTOUT_LINK_TARGET": str(target)}
        subprocess.run(["powershell", "-NoProfile", "-NonInteractive", "-Command",
                        "New-Item -ItemType Junction -Path $env:LEAN_CUTOUT_LINK "
                        "-Target $env:LEAN_CUTOUT_LINK_TARGET -ErrorAction Stop | Out-Null"],
                       env=env, check=True)
        if link.resolve() != target.resolve():
            raise ValueError(f"source link {path} resolved to a different directory")
        restored.append(path)
    return restored


def synthesize_lock(repo, package, config, directories, stack):
    entries, package_dir, _ = dependency_entries(repo, package, config)
    config_data = tomllib.loads(repo.read(config).decode("utf-8-sig"))
    chosen = {}
    pending = list(reversed(entries))
    while pending:
        entry = pending.pop()
        name = entry["name"]
        if entry["type"] != "git":
            raise ValueError(f"{package}: missing a lock for its path dependency {name}")
        revision = entry["rev"]
        if name in chosen:
            if chosen[name]["rev"] != revision:
                raise ValueError(f"{package}: incompatible required revisions for {name}")
            continue
        fetch = dependency_checkout(directories, name, revision)
        sources = GitSources(fetch, revision, stack)
        subdir = entry.get("subDir") or "."
        child_config = lake_config(sources, subdir)
        children, _, _ = dependency_entries(sources, subdir, child_config)
        pending.extend(child | {"inherited": True} for child in reversed(children))
        chosen[name] = {
            "type": "git", "name": name, "rev": revision, "subDir": entry.get("subDir"),
            "scope": entry.get("scope", ""), "url": entry.get("url") or entry.get("git"),
            "inputRev": entry.get("inputRev", revision), "inherited": entry.get("inherited", False),
            "configFile": posixpath.relpath(child_config, subdir),
            "manifestFile": entry.get("manifestFile", "lake-manifest.json"),
        }
    return {
        "version": "1.2.0", "name": config_data["name"], "packagesDir": package_dir,
        "packages": list(chosen.values()), "lakeDir": config_data.get("lakeDir", ".lake"),
        "fixedToolchain": config_data.get("fixedToolchain", False),
    }


def plan_workspace(sources, queue, directories, stack):
    work = []
    locations = {}
    for job in queue["jobs"]:
        package = job["package"]
        config = lake_config(sources, package)
        manifest = posixpath.join(package, "lake-manifest.json")
        generated = not sources.contains(manifest)
        if generated:
            if not config.endswith(".toml"):
                raise ValueError(f"{package}: build settings require an existing Lake lock")
            lock = synthesize_lock(sources, package, config, directories, stack)
        else:
            lock = json.loads(sources.read(manifest))
        packages_dir = lock.get("packagesDir") or ".lake/packages"
        paths = {}
        for entry in lock["packages"]:
            name = entry["name"]
            if module_file(name).removesuffix(".lean") != name:
                raise ValueError(f"unsupported dependency storage name: {name}")
            if entry["type"] == "git":
                git_dir = relative_path(posixpath.join(package, packages_dir, name))
                src = relative_path(posixpath.join(git_dir, entry.get("subDir") or "."))
                pin = (name, entry["rev"])
                if pin not in locations:
                    locations[pin] = dependency_checkout(directories, *pin)
                work.append((pin, git_dir, entry["url"]))
            elif entry["type"] == "path":
                src = relative_path(posixpath.join(package, entry["dir"]))
                git_dir = None
            else:
                raise ValueError(f"unknown source kind: {entry['type']}")
            paths[name] = {"directory": src, "config": entry["configFile"], "git_root": git_dir,
                           "pin": entry.get("rev")}
        job["project_config"] = config
        job["lake_lock"] = manifest
        job["dependency_layout"] = paths
        if generated:
            job["generated_lock"] = lock
    return work, locations


def cache_pin(pin, source, cache):
    name, revision = pin
    target = cache / f"{name}-{revision}"
    git("init", "--quiet", "--bare", target)
    git("-C", target, "fetch", "--quiet", "--depth=1", "--no-tags", source.resolve().as_uri(), revision)
    git("-C", target, "update-ref", "refs/heads/main", revision)
    git("-C", target, "symbolic-ref", "HEAD", "refs/heads/main")
    return target


def stage_pin(pin, target, origin, caches, assets):
    name, revision = pin
    checkout(caches[pin], revision, target)
    git("-C", target, "remote", "set-url", "origin", origin)
    if assets:
        source = assets / name / revision
        if source.is_dir():
            for asset in source.rglob("*"):
                if not asset.is_file():
                    continue
                logical = asset.relative_to(source)
                output = target / logical
                output.parent.mkdir(parents=True, exist_ok=True)
                if output.exists():
                    if output.read_bytes() != asset.read_bytes():
                        raise ValueError(f"generated input conflicts with tracked source: {output}")
                else:
                    shutil.copyfile(asset, output)


def verify_pin(workspace, job):
    (_, revision), directory, origin = job
    target = workspace / directory
    if git("-C", target, "rev-parse", "HEAD").decode().strip() != revision:
        raise ValueError(f"dependency revision differs from its Lake lock: {directory}")
    if git("-C", target, "remote", "get-url", "origin").decode().strip() != origin:
        raise ValueError(f"dependency origin differs from its Lake lock: {directory}")


def verify_layout(workspace, bundle_dir, job):
    workspace = filesystem_path(workspace)
    bundle_dir = filesystem_path(bundle_dir)
    for dep in job["dependency_layout"].values():
        path = workspace / dep["directory"] / dep["config"]
        if not path.is_file():
            raise ValueError(f"Lake dependency configuration is missing: {path}")
    if "manifest" not in job:
        return 0
    closure_path = bundle_dir / job["manifest"]
    report = json.loads(closure_path.read_bytes())
    resolved = {}
    for module, row in report["modules"].items():
        git_root = None
        if row["package"] != "project":
            git_root = job["dependency_layout"][row["package"]]["git_root"]
            # Source paths in a path package already include its project-relative
            # package directory. Git package paths are relative to its Git root.
        source = workspace / (git_root or ".") / row["source"]
        copied = closure_path.parent / module_file(module)
        if not source.is_file() or source.read_bytes() != copied.read_bytes():
            raise ValueError(f"{module} differs from its queued input at {source}")
        resolved[module] = source
    for asset, callers in report["compile_time_inputs"].items():
        expected = (closure_path.parent / asset).read_bytes()
        for caller in callers:
            relative = posixpath.relpath(asset, posixpath.dirname(module_file(caller)))
            path = Path(os.path.normpath(resolved[caller].parent / relative))
            original = filesystem_path(path.resolve())
            if not original.is_relative_to(filesystem_path(workspace.resolve())) or original.read_bytes() != expected:
                raise ValueError(f"{caller} uses a different compile-time input at {original}")
    return len(report["modules"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=REPO)
    parser.add_argument("--queue", type=Path, required=True, help="queue.json from queue_lean_cutouts.py")
    parser.add_argument("--packages", type=Path, action="append", default=[], help="repositories containing pinned Git objects")
    parser.add_argument("--asset-inputs", type=Path, help="generated inputs by package, Git revision, and source path")
    parser.add_argument("--out", type=Path, required=True, help="new directory for the original-layout workspace")
    parser.add_argument("--verify-existing", action="store_true", help="validate a previously staged workspace")
    parser.add_argument("--workers", type=int, default=1, choices=range(1, 13))
    args = parser.parse_args()
    queue = json.loads(args.queue.read_bytes())
    output = args.out.absolute()
    workspace = output / "project"
    revision = queue["project_revision"]
    if (output.exists() or output.is_symlink()) and not args.verify_existing:
        raise ValueError(f"output already exists: {output}")
    with ExitStack() as stack:
        sources = GitSources(args.repo, revision, stack)
        jobs, upstream = plan_workspace(sources, queue, args.packages, stack)
        if args.verify_existing:
            if git("-C", workspace, "rev-parse", "HEAD").decode().strip() != revision:
                raise ValueError("staged project revision differs from the queue")
            restored = []
            for path, (mode, _) in sources.files.items():
                if mode == b"120000":
                    link = workspace / path
                    if link.resolve() != (workspace / sources.resolve(path)).resolve():
                        raise ValueError(f"staged source link differs from its Git target: {path}")
                    if not link.is_symlink():
                        restored.append(path)
        else:
            output.mkdir()
            checkout(args.repo, revision, workspace)
            remote = subprocess.run(["git", "-C", str(args.repo), "remote", "get-url", "origin"],
                                    capture_output=True, text=True)
            if remote.returncode == 0:
                git("-C", workspace, "remote", "set-url", "origin", remote.stdout.strip())
            restored = restore_directory_links(workspace, sources)
        for job in queue["jobs"]:
            if (lock := job.pop("generated_lock", None)) is not None:
                path = workspace / job["lake_lock"]
                if args.verify_existing:
                    if json.loads(path.read_bytes()) != lock:
                        raise ValueError(f"generated Lake lock differs from the plan: {path}")
                else:
                    with path.open("x", encoding="utf-8", newline="\n") as stream:
                        json.dump(lock, stream, indent=2)
                        stream.write("\n")
                job["lock_generated_from_pins"] = True
        if not args.verify_existing:
            print(f"Staging {len(jobs)} dependency slots from {len(upstream)} exact revisions.", flush=True)
            with tempfile.TemporaryDirectory(prefix="pin-objects-", dir=output) as temp:
                with ThreadPoolExecutor(max_workers=args.workers) as executor:
                    futures = {executor.submit(cache_pin, pin, location, Path(temp)): pin
                               for pin, location in upstream.items()}
                    caches = {futures[future]: future.result() for future in as_completed(futures)}
                    futures = [executor.submit(stage_pin, pin, workspace / target, origin, caches, args.asset_inputs)
                               for pin, target, origin in jobs]
                    for future in as_completed(futures):
                        future.result()
        print("Checking original package paths and source bytes against the queue.", flush=True)
        for job in queue["jobs"]:
            for path in (job["project_config"], job["lake_lock"]):
                if sources.contains(path) and (workspace / path).read_bytes() != sources.read(path):
                    raise ValueError(f"staged Lake configuration differs from the original: {path}")
        with ThreadPoolExecutor(max_workers=args.workers) as executor:
            pins = [executor.submit(verify_pin, workspace, job) for job in jobs]
            for pin in as_completed(pins):
                pin.result()
            checks = {executor.submit(verify_layout, workspace, args.queue.parent, job): job
                      for job in queue["jobs"]}
            for count, future in enumerate(as_completed(checks), start=1):
                checks[future]["verified_source_modules"] = future.result()
                if count % 10 == 0:
                    print(f"Checked {count}/{len(checks)} packages.", flush=True)
        queue["workspace"] = "project"
        queue["restored_directory_links"] = restored
        queue["workspace_verification"] = "ORIGINAL_PATHS_AND_SOURCE_BYTES_CHECKED"
        (output / "workspace.json").write_text(json.dumps(queue, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Verified project layout for {len(queue['jobs'])} packages at {workspace}", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
