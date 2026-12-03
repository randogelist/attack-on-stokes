#!/usr/bin/env python3
"""Stage the pinned HVR moment-measure and H00 endpoint checks."""
import argparse
import hashlib
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
from packet_workspace import read_json, stage_workspace
from ProjectOwners.packet import packet


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path, help="new directory for the linked Lake workspace")
    args = parser.parse_args()
    register = read_json(HERE / "endpoints.json")
    contexts = read_json(HERE.parent / "ProjectOwners/endpoints.json")["contexts"]
    plan = packet.make_plan(contexts, ["POHilbert"])
    graph = read_json(REPO / plan["graph"])
    if graph["revision"] != register["upstream_revision"]:
        raise ValueError("The retained HVR closure and the endpoint owners have different revisions.")
    for wrapper in plan["targets"].values():
        del plan["modules"][wrapper]
    addition = register["additional_source"]
    plan["modules"][addition["module"]] = str((HERE / addition["local_path"]).relative_to(REPO))
    for module, path in plan["modules"].items():
        expected = addition["git_blob"] if module == addition["module"] else graph["nodes"][module]["upstream_blob"]
        data = (REPO / path).read_bytes()
        if hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest() != expected:
            raise ValueError(f"{path} differs from its pinned upstream Git blob.")
    plan["targets"] = {ep["id"]: ep["selector_module"] for ep in register["endpoints"]}
    for ep in register["endpoints"]:
        plan["modules"][ep["selector_module"]] = str((HERE / ep["selector_path"]).relative_to(REPO))
    stage_workspace(REPO, plan, args.destination, packet.lakefile(plan))


if __name__ == "__main__":
    main()
