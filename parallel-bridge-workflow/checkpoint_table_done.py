# WORKED_THROUGH_BEGIN
# disposition: retired
# reason: historical checkpoint-table renderer depends on the retired scheduler and root README markers that no longer exist
# canonical state: endpoints/MMSM_ENDPOINTS.* for MMSM; endpoints/CHECKPOINT_DIMENSIONAL_ENDPOINTS.* for the wider proposed matrix
# scope: complete static reread; no execution
#
#!/usr/bin/env python3
"""Check or refresh the two goal checklists in the main README."""
import argparse
from pathlib import Path
import tempfile

from checkpoint_dimensions import check_documents, validate_dimensions
from run import REPO, load_plan, read_json, validate_prerequisites


START = "<!-- checkpoint-table:start -->"
END = "<!-- checkpoint-table:end -->"


def bridge_routes(scheduled, tracking):
    dependencies = {key: row["prerequisites"] for key, row in scheduled.items()}
    for key, bridge in tracking["planned_bridges"].items():
        if key in dependencies or not key.strip():
            raise ValueError(f"duplicate or empty planned bridge ID: {key!r}")
        validate_prerequisites(key, bridge["requires"])
        dependencies[key] = bridge["requires"]

    routes, visiting = {}, set()

    def visit(key):
        if key in visiting:
            raise ValueError(f"cyclic checkpoint prerequisite at {key}")
        if key not in dependencies:
            raise ValueError(f"unknown checkpoint prerequisite: {key}")
        if key not in routes:
            visiting.add(key)
            route = {key}
            for dependency in dependencies[key]:
                route.update(visit(dependency))
            routes[key] = route
            visiting.remove(key)
        return routes[key]

    for key in dependencies:
        visit(key)
    return routes


def render_table(frontier, scheduled):
    tracking = frontier["checkpoint_bridge_tracking"]
    routes = bridge_routes(scheduled, tracking)
    accepted = tracking["accepted_bridge_evidence"]
    for key, receipt in accepted.items():
        if key not in routes or not isinstance(receipt, str) or not receipt.strip():
            raise ValueError(f"unknown bridge or missing evidence for {key}")
    lines = ["| Done | Checkpoint | Goal | Registered target | Bridges to close |",
             "| --- | --- | --- | --- | ---: |"]
    for name in ("Major", "Mejor"):
        goals = frontier["checkpoints"]["Checkpoint_" + name]["goals"]
        if len(goals) != 4 or len({goal["name"] for goal in goals}) != 4:
            raise ValueError(f"Checkpoint_{name} requires four different goals")
        for goal in goals:
            label, target, roots = goal["tracker_label"], goal["tracker_target"], goal["bridge_roots"]
            if any(not isinstance(s, str) or not s.strip() or any(c in s for c in "|\r\n")
                   for s in (label, target)):
                raise ValueError(f"invalid Markdown table cell for {goal['name']}")
            validate_prerequisites(label, roots)
            if not roots or set(roots) - routes.keys():
                raise ValueError(f"{label}: missing or unknown bridge roots")
            remaining = set().union(*(routes[key] for key in roots)) - accepted.keys()
            receipt = goal["accepted_goal_evidence"]
            if receipt is not None and (not isinstance(receipt, str) or not receipt.strip()):
                raise ValueError(f"{label}: expected an evidence reference or null")
            mark = "☑" if receipt and not remaining else "☐"
            lines.append(f"| {mark} | {name} | {label} | {target} | {len(remaining)} |")
    return "\n".join(lines)


def refresh(path, table, write):
    content = path.read_bytes()
    lines = content.splitlines(keepends=True)
    bounds = []
    for marker in (START, END):
        matches = [i for i, line in enumerate(lines) if line.rstrip(b"\r\n") == marker.encode()]
        if len(matches) != 1:
            raise ValueError(f"expected exactly one {marker} in {path.name}")
        bounds.append(matches[0])
    start, end = bounds
    if start >= end:
        raise ValueError("the checkpoint table markers are out of order")
    newline = "\r\n" if lines[start].endswith(b"\r\n") else "\n"
    section = (table.replace("\n", newline) + newline).encode()
    updated = b"".join(lines[:start + 1]) + section + b"".join(lines[end:])
    if updated != content:
        if not write:
            raise ValueError("checkpoint table is stale; run checkpoint_table.py --write")
        with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as stream:
            temporary = Path(stream.name)
        try:
            temporary.write_bytes(updated)
            temporary.chmod(path.stat().st_mode)
            temporary.replace(path)
        finally:
            if temporary.exists():
                temporary.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="check the table (default)")
    mode.add_argument("--write", action="store_true", help="refresh the marked README table")
    mode.add_argument("--meter", action="store_true", help="show accepted proofs for the scheduled public bridges")
    args = parser.parse_args()
    _, scheduled, _ = load_plan()
    frontier = read_json(REPO / "endpoints" / "MAIN_FRONTIER.json")
    matrix = read_json(REPO / frontier["checkpoint_bridge_tracking"]["dimensional_endpoint_register"])
    validate_dimensions(matrix, frontier)
    check_documents(matrix, REPO)
    table = render_table(frontier, scheduled)
    if args.meter:
        accepted = frontier["checkpoint_bridge_tracking"]["accepted_bridge_evidence"]
        closed = [key for key in scheduled if key in accepted]
        print(f"Public bridge meter: {len(closed)}/{len(scheduled)} closed")
        for key in closed:
            print(f"  {key}  {accepted[key]}")
    else:
        refresh(REPO / "README.md", table, args.write)


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, TypeError, ValueError) as error:
        raise SystemExit(str(error))

# WORKED_THROUGH_END
# disposition confirmed: obsolete table updater retired; no evidence status changed
