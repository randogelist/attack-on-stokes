#!/usr/bin/env python3
"""Replay a native PriorityBase build without compiling its dependencies."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

TARGETS = {
    "H0108": (
        "01-H0108",
        "PriorityBase/H0108",
        "PriorityBase.H0108",
        ["PriorityBase.nseAB_iff_two_obstruction_transfers"],
    ),
    "PR01": (
        "02-PR01",
        "PriorityBase/PR01",
        "PriorityBase.PR01",
        ["PriorityBase.PR01"],
    ),
    "PO07": (
        "03-PO07",
        "PriorityBase/PO07",
        "PriorityBasePO07",
        ["PriorityBase.PO07","PriorityBase.PO07_every_path"],
    ),
    "H12Small": (
        "04-H12Small",
        "PriorityBase/H12Small",
        "PriorityBase.H12Small",
        ["PriorityBase.H12_sigma_0_small_initialisation"],
    ),
    "AHVRPNT": (
        "07-AHVRPNT-Assembly",
        "LeanCutout/CompilePackets/AHVRPNT",
        "AHVRPNTChecks.PriorityBase",
        ["PriorityBase.AHVRPNT.principal_reconstruction"],
    ),
    "MaximalClassicalFront": (
        "08-MaximalClassicalFront",
        "PriorityBase/CanonicalIdentities",
        "PriorityIdentities.MaximalClassicalFront",
        ["MethbokeAddon.WeakFouriermanB.smooth_datum_maximal_classical_front_exists"],
    ),
    "SafeH1Restart": (
        "09-SafeH1Restart",
        "PriorityBase/CanonicalIdentities",
        "PriorityIdentities.SafeH1Restart",
        ["MethbokeAddon.QuasiFeffermanA.LerayHopf.exists_safe_h1_restart"],
    ),
    "PhysicalH1SigmaSectors": (
        "10-PhysicalH1SigmaSectors",
        "PriorityBase/CanonicalIdentities",
        "PriorityIdentities.PhysicalH1SigmaSectors",
        ["MethbokeAddon.QuasiFeffermanA.sum_norm_physicalH1SigmaSector_sq"],
    ),
    "CanonicalEnstrophy": (
        "11-CanonicalEnstrophy",
        "PriorityBase/CanonicalIdentities",
        "PriorityIdentities.CanonicalEnstrophy",
        ["MethbokeAddon.EhrenfestObstruction.initial_front_eventual_canonical_enstrophy_bound"],
    ),
    "HelicalPower": (
        "12-HelicalPower",
        "PriorityBase/CanonicalIdentities",
        "PriorityIdentities.HelicalPower",
        ["MethbokeAddon.FDSNR3.phaseSlice_helicalPower"],
    ),
}
MATHLIB = "db584cd6d46c92f209a44c0f1c829460d327499d"
TOOLBIN = Path("/opt/lean/toolchains/lean-4.33.0-linux/bin")
CACHE = Path("/var/cache/leaner-e-attack-on-stokes")

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("endpoint", choices=TARGETS)
parser.add_argument("revision")
args = parser.parse_args()
repo = Path.cwd()
revision = subprocess.check_output(
    ["git", "rev-parse", "--verify", "HEAD"], text=True
).strip()
if revision != args.revision:
    raise SystemExit("CI checkout does not match the requested source revision")
if "microsoft" not in Path("/proc/sys/kernel/osrelease").read_text().lower():
    raise SystemExit("Certification requires native WSL")
if Path("/proc/1/comm").read_text().strip() != "systemd" or any(
    Path(p).exists() for p in ("/.dockerenv", "/run/.containerenv")
):
    raise SystemExit("Certification requires the native systemd environment")

lane_name, directory, module, declarations = TARGETS[args.endpoint]
lane = Path("/var/lib/leaner-stokes-builds") / revision / lane_name
if (lane / "exit-code").read_text().strip() != "0":
    raise SystemExit("The local build did not record a pass")
source = lane / "source"
project = source / directory
records = subprocess.check_output(["git", "ls-tree", "-r", "-z", revision])
for record in records.split(b"\0"):
    if not record:
        continue
    header, filename = record.split(b"\t", 1)
    mode, kind, expected = header.split()
    if kind != b"blob":
        continue
    path = source / os.fsdecode(filename)
    content = os.fsencode(os.readlink(path)) if mode == b"120000" else path.read_bytes()
    blob = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
    if blob != expected.decode():
        raise SystemExit(f"Local build source differs from {revision}: {os.fsdecode(filename)}")

packages = (project / ".lake/packages").resolve(strict=True)
foundation = CACHE / ".stokes-foundations" / "4.33.0" / MATHLIB
if foundation not in packages.parents:
    raise SystemExit("The build does not use the pinned native foundation")
env = dict(os.environ, PATH=f"{TOOLBIN}:{os.environ['PATH']}", LEAN_NUM_THREADS="1",
           LAKE_CACHE_DIR=str(CACHE / "4.33.0" / MATHLIB), LAKE_RESTORE_ARTIFACTS="true")
for variable in ("LEAN_PATH", "LEAN_SRC_PATH", "LAKE_PACKAGES_DIR", "LAKE_ARTIFACT_CACHE"):
    env.pop(variable, None)
locked = [p for p in json.loads((project / "lake-manifest.json").read_text())["packages"]
          if p["type"] == "git"]
offset = int(env.get("GIT_CONFIG_COUNT", "0"))
for index, package in enumerate(locked, start=offset):
    path = (packages / package["name"]).resolve(strict=True)
    env[f"GIT_CONFIG_KEY_{index}"] = "safe.directory"
    env[f"GIT_CONFIG_VALUE_{index}"] = str(path)
    actual = subprocess.check_output(["git", "-c", f"safe.directory={path}", "-C", str(path), "rev-parse", "HEAD"],
                                     env=env, text=True).strip()
    if actual != package["rev"]:
        raise SystemExit(f"Dependency revision mismatch for {package['name']}")

env["GIT_CONFIG_COUNT"] = str(offset + len(locked))
lake = TOOLBIN / "lake"
lean = TOOLBIN / "lean"
compiler = subprocess.check_output([lean, "--version"], text=True).strip()
if "commit d8b18978322de05a8f3dba51ef03cf5461676c17" not in compiler:
    raise SystemExit("Unexpected Lean compiler revision")
subprocess.run([lake, "--no-cache", "--no-build", "build", f"+{module}:leanArts"],
               cwd=project, env=env, check=True)
with tempfile.TemporaryDirectory(prefix="priority-certify-") as directory:
    probe = Path(directory) / "Verify.lean"
    checks = "".join(f"#check @{name}\n" for name in declarations)
    probe.write_text(f"import {module}\n{checks}")
    subprocess.run([lake, "env", lean, "-j1", probe], cwd=project, env=env, check=True)
artifact = project / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
receipt = {
    "endpoint": args.endpoint,
    "declarations": declarations,
    "source_revision": revision,
    "compiler": compiler,
    "mathlib_revision": MATHLIB,
    "artifact_sha256": hashlib.sha256(artifact.read_bytes()).hexdigest(),
    "verification": "native warm replay and exact declaration import",
}
print(json.dumps(receipt, indent=2))
if summary := os.environ.get("GITHUB_STEP_SUMMARY"):
    with open(summary, "a") as stream:
        stream.write(f"## {args.endpoint} passed\n\n")
        stream.write(f"Source `{revision}`\n\n")
        for declaration in declarations:
            stream.write(f"- `{declaration}`\n")
        stream.write(f"Artifact SHA-256 `{receipt['artifact_sha256']}`\n")
