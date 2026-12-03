"""Compare a fresh reduced materializer export with the imported Leaner project."""
import argparse
import hashlib
import os
from pathlib import Path
import subprocess

SOURCE_COMMIT = "2174a7c0c4ade772339295ce0b792a1139e34386"
PACKET = Path("LeanCutout/CompilePackets/AHVRPNT")


def is_build_input(path):
    return (path.suffix == ".lean"
            or path.name in {"lake-manifest.json", "lakefile.toml", "lean-toolchain"}
            or path == PACKET / "endpoints.json")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("export", type=Path, help="Workspace root produced by materialize.py --reduced")
    parser.add_argument("--checkout", type=Path, default=Path.cwd(),
                        help="Attack on Stokes checkout containing the imported reduction commit")
    args = parser.parse_args()
    listing = subprocess.check_output([
        "git", "-C", str(args.checkout), "ls-tree", "-r", "-z", SOURCE_COMMIT, "--", "LeanCutout",
    ])
    expected = {}
    for entry in listing.split(b"\0"):
        if entry:
            metadata, name = entry.split(b"\t", 1)
            path = Path(os.fsdecode(name))
            if is_build_input(path):
                expected[path] = metadata.split()[2].decode("ascii")

    actual = set()
    for root, dirs, names in os.walk(args.export / "LeanCutout"):
        relative = Path(root).relative_to(args.export)
        dirs[:] = [d for d in dirs if d != ".lake" and relative / d != PACKET / "reductions"]
        actual.update(relative / name for name in names if is_build_input(relative / name))

    errors = [f"missing {p}" for p in sorted(expected.keys() - actual)]
    errors.extend(f"unexpected {p}" for p in sorted(actual - expected.keys()))
    for path in sorted(actual & expected.keys()):
        data = (args.export / path).read_bytes()
        header = f"blob {len(data)}\0".encode("ascii")
        if hashlib.sha1(header + data).hexdigest() != expected[path]:
            errors.append(f"changed {path}")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"Verified {len(expected)} build and selector inputs against Leaner commit {SOURCE_COMMIT[:7]}.")


if __name__ == "__main__":
    main()
