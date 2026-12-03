"""Stage the pinned QQRH source closure as a standalone Lake package."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil


DIRECTORY = Path(__file__).resolve().parent
REPOSITORY = DIRECTORY.parents[2]


def stage(destination):
    catalog = json.loads((DIRECTORY / "sources.json").read_text(encoding="utf-8"))
    foundation = (REPOSITORY / catalog["foundation_lock"]).read_bytes().replace(b"\r\n", b"\n")
    if hashlib.sha256(foundation).hexdigest() != catalog["foundation_lock_sha256"]:
        raise ValueError("The dependency lock differs from the verified QQRH foundation")
    lock = json.loads(foundation)
    lock["name"] = "RemoteQQRH"
    mathlib = next(dep for dep in lock["packages"] if dep["name"] == "mathlib")
    sources = {}
    for module, record in catalog["modules"].items():
        content = (REPOSITORY / record["source"]).read_bytes()
        # The pinned Git blobs use LF. Windows checkouts can expose CRLF.
        content = content.replace(b"\r\n", b"\n")
        if hashlib.sha256(content).hexdigest() != record["sha256"]:
            raise ValueError(f"{module}: source differs from the upstream Git blob")
        sources[module] = content

    destination.mkdir(parents=True, exist_ok=False)
    for module, content in sources.items():
        path = destination.joinpath(*module.split(".")).with_suffix(".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)
    shutil.copyfile(DIRECTORY / "RemoteQQRHChecks.lean", destination / "RemoteQQRHChecks.lean")
    (destination / "lean-toolchain").write_text(catalog["lean_toolchain"] + "\n", encoding="utf-8")
    (destination / "lake-manifest.json").write_text(json.dumps(lock, indent=2) + "\n", encoding="utf-8")
    config = [
        'name = "RemoteQQRH"',
        'defaultTargets = ["RemoteQQRHChecks"]',
        "fixedToolchain = true",
        "enableArtifactCache = true",
        "",
        "[[require]]",
        'name = "mathlib"',
        f'git = {json.dumps(mathlib["url"])}',
        f'rev = {json.dumps(mathlib["rev"])}',
        "",
        "[[lean_lib]]",
        'name = "RemoteQQRHSources"',
        "roots = []",
        f"globs = {json.dumps(sorted(sources))}",
        "",
        "[[lean_lib]]",
        'name = "RemoteQQRHChecks"',
    ]
    (destination / "lakefile.toml").write_text("\n".join(config) + "\n", encoding="utf-8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    command = commands.add_parser("stage", help="create a fresh Lake workspace")
    command.add_argument("destination", type=Path)
    stage(parser.parse_args().destination.resolve())
