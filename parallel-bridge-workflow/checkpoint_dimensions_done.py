# WORKED_THROUGH_BEGIN
# disposition: migrated
# canonical replacement: endpoints/validate_checkpoint_dimensions.py
# scope: complete static reread; no Lean, Lake, kernel, network, or hashing execution
#
#!/usr/bin/env python3
"""Check dimensional coverage of the proposed checkpoint endpoints, using source metadata only."""
import json
from pathlib import Path
import re


DOMAINS = {"T^d", "R^d"}
ENDPOINT_SCOPES = {
    "Forced FDSN": ("forced-fdsn", "all_contexts_with_scoped_seed_families"),
    "Unforced GGH": ("unforced-ggh", "all_calibrated_finite_horizons"),
    "Unforced Ehrenfest obstruction": ("ehrenfest-obstruction", "all_contexts_law_exists_one_witness"),
    "Unforced constructive conjecture": ("constructive-conjecture", "all_data_in_all_contexts"),
    "Unforced QFB": ("qfb", "one_cutoff_for_all_paths_of_each_datum"),
    "Unforced domain equivalence": ("domain-equivalence", "both_directions_same_dimension_and_viscosity"),
    "Unforced Fourierman": ("weak-fourierman", "finite_budget_on_the_same_maximal_front"),
    "Unforced Measureman": ("measureman", "varying_gaussians_for_each_context"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate_strata(strata):
    """Cover every integer >= 2 exactly once; distinguish d=2,3,4 and the unbounded tail."""
    require(isinstance(strata, dict) and strata, "dimension strata are missing")
    for key, bounds in strata.items():
        require(isinstance(bounds, list) and len(bounds) == 2, f"{key}: invalid bounds")
        low, high = bounds
        require(type(low) is int and (high is None or (type(high) is int and high >= low)),
                f"{key}: invalid integer interval")
    next_dimension = 2
    for key, (low, high) in sorted(strata.items(), key=lambda entry: entry[1][0]):
        require(low == next_dimension, f"{key}: dimension partition has a gap or overlap")
        require(low > 4 or low == high, f"{key}: dimensions 2, 3 and 4 need separate cells")
        next_dimension = None if high is None else high + 1
    require(next_dimension is None, "dimension partition has no unbounded final interval")


def validate_case(anchor, case, low):
    if anchor == "domain-equivalence":
        require(case.get("to_domain") in DOMAINS - {case["domain"]},
                f"{anchor}: missing or reversed destination for {case['domain']}")
    if anchor == "forced-fdsn":
        if low == 2:
            scope = "outside_seed_target"
        elif low == 3:
            scope = "native_3d_seed"
        elif case["domain"] == "T^d":
            scope = "periodic_suspension"
        else:
            scope = "open_pure_euclidean_lift"
        require(case.get("singular_scope") == scope,
                f"{anchor}: incorrect singular-transfer scope for {case['domain']} at d={low}")


def validate_dimensions(matrix, frontier):
    """Validate all checkpoint goals and return the number of domain/stratum assignments."""
    require(matrix.get("schema") == "checkpoint-dimensional-endpoints-v1"
            and matrix.get("status") == "proposed", "expected a proposed endpoint matrix")
    require(set(matrix["domains"]) == DOMAINS, "both native domain types are required")
    strata = matrix["strata"]
    validate_strata(strata)
    expected_cells = {(domain, key) for domain in DOMAINS for key in strata}
    expected_goals = {(name, goal["name"]): goal["equation"]
                      for name, checkpoint in frontier["checkpoints"].items()
                      for goal in checkpoint["goals"]}
    seen_goals, anchors = set(), set()
    for goal in matrix["goals"]:
        pair, anchor = (goal["checkpoint"], goal["name"]), goal["anchor"]
        require(pair not in seen_goals and expected_goals.get(pair) == goal["equation"],
                f"{pair}: duplicate goal or mismatch with the master register")
        seen_goals.add(pair)
        require(anchor not in anchors and ENDPOINT_SCOPES.get(goal["name"]) == (anchor, goal.get("quantifier")),
                f"{pair}: duplicate anchor or mismatched endpoint scope")
        anchors.add(anchor)
        require(isinstance(goal["inputs"], list) and goal["inputs"]
                and all(isinstance(s, str) and s.strip() for s in goal["inputs"])
                and isinstance(goal["output"], str) and goal["output"].strip(),
                f"{anchor}: missing assembly inputs or output")
        if anchor == "domain-equivalence":
            require(goal.get("preserve") == ["d", "nu"], f"{anchor}: require fixed dimension and viscosity")
        cells = set()
        for case in goal["cases"]:
            domain, keys = case["domain"], case["strata"]
            require(domain in DOMAINS and isinstance(keys, list) and keys
                    and isinstance(case["realization"], str) and case["realization"].strip(),
                    f"{anchor}: invalid domain, dimension list or realization")
            for key in keys:
                require(key in strata and (domain, key) not in cells,
                        f"{anchor}: invalid or duplicate assignment for {domain}, {key}")
                validate_case(anchor, case, strata[key][0])
                cells.add((domain, key))
        require(cells == expected_cells, f"{anchor}: missing assignments {sorted(expected_cells - cells)}")
    require(seen_goals == set(expected_goals) and len(anchors) == len(ENDPOINT_SCOPES),
            "dimensional endpoints must cover every registered checkpoint goal")
    return len(expected_goals) * len(expected_cells)


def check_documents(matrix, root):
    text = (root / matrix["document"]).read_text(encoding="utf-8")
    headings = {re.sub(r"[^\w-]", "", s.lower().replace(" ", "-"))
                for s in re.findall(r"^#{1,6}\s+(.+)$", text, re.MULTILINE)}
    targets = headings | set(re.findall(r"""<a\s+(?:id|name)=["']([\w-]+)["']""", text))
    for goal in matrix["goals"]:
        require(goal["anchor"] in targets, f"missing endpoint document anchor: {goal['anchor']}")


def main():
    root = Path(__file__).resolve().parents[1]
    endpoints = root / "endpoints"
    matrix = json.loads((endpoints / "CHECKPOINT_DIMENSIONAL_ENDPOINTS.json").read_text(encoding="utf-8"))
    frontier = json.loads((endpoints / "MAIN_FRONTIER.json").read_text(encoding="utf-8"))
    count = validate_dimensions(matrix, frontier)
    check_documents(matrix, root)
    print(f"Checked {count} proposed checkpoint/domain/dimension assignments.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, TypeError, ValueError) as error:
        raise SystemExit(str(error))

# WORKED_THROUGH_END
# disposition confirmed: validator migrated; this workflow copy is historical
