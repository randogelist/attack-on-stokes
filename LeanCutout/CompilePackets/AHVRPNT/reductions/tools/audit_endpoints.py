"""Compare declaration types and axiom sets in two built AHVRPNT exports."""
import argparse
import json
from pathlib import Path

from workspace import PACKET, build_libraries, check_pair, run_lean


AUDIT = """import AHVRPNTChecks
import AHVRPNTChecks.PriorityBase
import Lean
open Lean Elab Command Meta
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  for (decl, path) in (ROWS : List (String × String)) do
    let name := decl.toName
    let some current := env.find? name | throwError m!"Missing {name}"
    let (data, _) ← Lean.readModuleData path
    let some old := data.constants.find? (·.name == name) | throwError m!"Missing baseline {name}"
    let originalType := old.type.instantiateLevelParams old.levelParams (current.levelParams.map Level.param)
    unless (← liftTermElabM (withTransparency .all (isDefEq originalType current.type))) do
      throwError m!"Type difference for {name}"
    let axioms := (← Lean.collectAxioms name).qsort Name.lt
    IO.println s!"CHECKED {name} {axioms}"
"""


def audit(workspace, lean, declarations, program):
    packet = workspace / PACKET
    reports = {}
    for line in run_lean(workspace, lean, program, build_libraries(packet)):
        if line.startswith("CHECKED "):
            _, name, axioms = line.split(" ", 2)
            reports[name] = axioms
    if reports.keys() != declarations:
        raise ValueError(f"Incomplete endpoint audit in {packet}")
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path, help="built release workspace")
    parser.add_argument("reduced", type=Path, help="built reduced workspace")
    parser.add_argument("--lean", default="lean", help="pinned Lean executable")
    args = parser.parse_args()
    baseline, reduced = (path.resolve(strict=True) for path in (args.baseline, args.reduced))
    original = check_pair(baseline, reduced, args.lean)
    owners = [(row["declaration"], row["owner_module"]) for row in original["endpoints"]]
    owners.append(("PriorityBase.AHVRPNT.principal_reconstruction", "AHVRPNTChecks.PriorityBase"))
    library = baseline / PACKET / ".lake/build/lib/lean"
    rows = []
    for declaration, module in owners:
        artifact = (library / Path(*module.split("."))).with_suffix(".olean").resolve(strict=True)
        rows.append(f"({json.dumps(declaration)}, {json.dumps(str(artifact), ensure_ascii=False)})")
    program = AUDIT.replace("ROWS", "[" + ", ".join(rows) + "]")
    names = {name for name, _ in owners}
    old = audit(baseline, args.lean, names, program)
    new = audit(reduced, args.lean, names, program)
    for name in old:
        if old[name] != new[name]:
            raise SystemExit(f"Axioms differ for {name}: {old[name]} -> {new[name]}")
        print(f"CHECKED {name} {new[name]}")
    print(f"Verified the original types and axiom sets for {len(names)} declarations.")


if __name__ == "__main__":
    main()
