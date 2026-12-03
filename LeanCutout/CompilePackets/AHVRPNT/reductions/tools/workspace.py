"""Common paths and toolchain checks for a materialized AHVRPNT package."""
import json
import os
from pathlib import Path
import re
import subprocess


PACKET = Path("LeanCutout/CompilePackets/AHVRPNT")


def read_register(export):
    return json.loads((export / PACKET / "endpoints.json").read_text())


def check_lean(export, lean):
    pin = (export / PACKET / "lean-toolchain").read_text().strip()
    version = subprocess.check_output([lean, "--version"], cwd=export / PACKET, text=True)
    found = re.search(r"Lean \(version ([^, )]+)", version)
    if not found or f"leanprover/lean4:v{found[1]}" != pin:
        raise ValueError(f"{pin} required, found {version.strip()}")


def run_lean(export, lean, program, libraries=()):
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, libraries))
    result = subprocess.run([lean, "-j1", "--stdin"], cwd=export / PACKET, env=env,
                            input=program, text=True, stdout=subprocess.PIPE)
    if result.returncode:
        raise SystemExit(result.stdout or f"Lean exited with {result.returncode}")
    return result.stdout.splitlines()


def check_pair(baseline, reduced, lean):
    original = read_register(baseline)
    updated = read_register(reduced)
    for root in (baseline, reduced):
        check_lean(root, lean)
    for field in ("release_commit", "mathlib_revision", "lean_toolchain"):
        if original[field] != updated[field]:
            raise ValueError(f"endpoint registers disagree on {field}")
    manifest = PACKET / "lake-manifest.json"
    if (baseline / manifest).read_bytes() != (reduced / manifest).read_bytes():
        raise ValueError("baseline and reduced packages require identical Lake manifests")
    if [(r["id"], r["declaration"]) for r in original["endpoints"]] != [
            (r["id"], r["declaration"]) for r in updated["endpoints"]]:
        raise ValueError("release endpoint declarations differ")
    return original


def build_libraries(packet):
    manifest = json.loads((packet / "lake-manifest.json").read_text())
    packages = [packet]
    for item in manifest["packages"]:
        if item["type"] == "path":
            packages.append(packet / item["dir"])
        elif item["type"] == "git":
            dep = (packet / manifest["packagesDir"] / item["name"]).resolve(strict=True)
            revision = subprocess.check_output(
                ["git", "-c", f"safe.directory={dep}", "-C", dep, "rev-parse", "HEAD"], text=True
            ).strip()
            if revision != item["rev"]:
                raise ValueError(f"{dep} is at {revision}, expected {item['rev']}")
            packages.append(dep)
        else:
            raise ValueError(f"Unknown dependency type: {item['type']}")
    return [package / ".lake/build/lib/lean" for package in packages]
