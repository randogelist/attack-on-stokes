"""Export the native AHVRPNT package and its five committed source roots. No compiler calls."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

PACKET = Path("LeanCutout/CompilePackets/AHVRPNT")
REGISTER = PACKET / "endpoints.json"


def git(checkout, *args):
    return ["git", "--no-replace-objects", "-C", str(checkout), *args]


def read_git(checkout, *args):
    return subprocess.check_output(git(checkout, *args))


def tracked_files(checkout, commit, register):
    roots = [p.rstrip("/") + "/" for p in register["source_root_by_lake_package"].values()]
    batch_path = "LeanCutout/BATCH_72_IMPORT_CLOSURE.json"
    batch = json.loads(read_git(checkout, "show", f"{commit}:{batch_path}"))
    base = json.loads(read_git(checkout, "show", f"{commit}:{batch['existing_source_register']}"))
    sources = {}
    for row in [*base["sources"], *batch["additional_sources"]]:
        path = row["path"]
        if path in sources or not any(path.startswith(root) for root in roots):
            raise ValueError(f"Unexpected source register entry {path}")
        sources[path] = row.get("effective_git_blob", row["source_blob"]).encode("ascii")
    listing = read_git(checkout, "ls-tree", "-r", "-z", "--full-tree", commit, "--",
                       PACKET.as_posix(), *(p.rstrip("/") for p in roots))
    result = {}
    for entry in listing.split(b"\0"):
        if not entry:
            continue
        metadata, raw_path = entry.split(b"\t", 1)
        mode, kind, oid = metadata.split()
        name = os.fsdecode(raw_path)
        path = Path(name)
        if path.is_absolute() or ".." in path.parts:
            raise ValueError(f"Unexpected tracked path {name!r}")
        if name.startswith(PACKET.as_posix() + "/") or name in sources:
            if kind != b"blob" or mode not in (b"100644", b"100755"):
                raise ValueError(f"Expected regular tracked file at {name}")
            if name in sources and oid != sources[name]:
                raise ValueError(f"Source differs from its registered Git blob at {name}")
            result[name] = oid
    missing = sources.keys() - result.keys()
    if missing:
        raise ValueError(f"Missing registered sources: {', '.join(sorted(missing))}")
    for endpoint in register["endpoints"]:
        required = [endpoint["owner_path"], (PACKET / endpoint["check_file"]).as_posix()]
        for path in required:
            if path not in result:
                raise ValueError(f"{endpoint['id']} needs missing source {path}")
    return result


def export_blobs(checkout, files, output):
    # Request and consume one object at a time; large exports need no full-tree buffer.
    with subprocess.Popen(git(checkout, "cat-file", "--batch"), stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
        try:
            for path, oid in files.items():
                proc.stdin.write(oid + b"\n")
                proc.stdin.flush()
                header = proc.stdout.readline().split()
                if len(header) != 3 or header[:2] != [oid, b"blob"]:
                    raise ValueError(f"Git object unavailable for {path}")
                size = int(header[2])
                content = proc.stdout.read(size)
                if len(content) != size or proc.stdout.read(1) != b"\n":
                    raise ValueError(f"Incomplete source for {path}")
                dest = output / path
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(content)
        finally:
            proc.stdin.close()
        if proc.wait():
            raise ValueError("Git source export failed")


def bind_cached_packages(package, cached):
    cached = cached.resolve(strict=True)
    lock = json.loads((package / "lake-manifest.json").read_bytes())
    for item in lock["packages"]:
        if item["type"] == "git":
            actual = read_git(cached / item["name"], "rev-parse", "--verify", "HEAD").decode().strip()
            if actual != item["rev"]:
                raise ValueError(f"Unexpected cached revision for {item['name']}: {actual}")
    if not (cached / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        raise ValueError(f"Cached Mathlib.olean is missing under {cached}")
    native_dir = package / ".lake"
    native_dir.mkdir(exist_ok=True)
    (native_dir / "packages").symlink_to(cached, target_is_directory=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, required=True, help="Local Git checkout or bare repository")
    parser.add_argument("--commit", required=True, help="Full consumer commit containing the native packet")
    parser.add_argument("--output", type=Path, required=True, help="New directory for the shared source workspace")
    parser.add_argument("--reduced", action="store_true", help="Apply the Leaner dependency reductions to the exported release sources")
    parser.add_argument("--packages", type=Path, help="Existing Lake packages directory with pinned compiled Mathlib")
    args = parser.parse_args()
    if not re.fullmatch(r"[a-f0-9]{40}|[a-f0-9]{64}", args.commit):
        parser.error("--commit requires the full consumer Git object ID")
    actual = read_git(args.checkout, "rev-parse", "--verify", args.commit + "^{commit}").decode().strip()
    if actual != args.commit:
        parser.error("The requested commit is unavailable")
    register = json.loads(read_git(args.checkout, "show", f"{args.commit}:{REGISTER.as_posix()}"))
    files = tracked_files(args.checkout, args.commit, register)
    output = args.output.absolute()
    output.mkdir(parents=True, exist_ok=False)
    try:
        export_blobs(args.checkout, files, output)
        package = output / PACKET
        if args.reduced:
            # Treat the export as a standalone tree even if it is inside a Git checkout.
            env = dict(os.environ, GIT_CEILING_DIRECTORIES=str(output.parent.resolve()))
            subprocess.run(["git", "apply", str(package / "reductions/leaner.patch")],
                           cwd=output, env=env, check=True)
            helpers = package / "reductions/replay"
            if helpers.is_dir():
                # The standalone replay tools resolve the LeanCutout tree from their own directory.
                for name in ("build-local", "check-affected", "export-local", "local_sources.py"):
                    target = output / name
                    shutil.copyfile(helpers / name, target)
                    if name != "local_sources.py":
                        target.chmod(target.stat().st_mode | 0o111)
        if args.packages:
            bind_cached_packages(package, args.packages)
    except BaseException:
        shutil.rmtree(output)
        raise
    print(f"Prepared {len(register['endpoints'])} endpoint checks in {package}")
    print("Pinned dependency cache bound." if args.packages else "Source preparation only. Foundation cache has not been bound.")


if __name__ == "__main__":
    main()
