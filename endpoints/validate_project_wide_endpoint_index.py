#!/usr/bin/env python3
"""Static validator for the project-wide endpoint indexes.

This script performs repository-local JSON and path checks only. It does not
run Lean, Lake, a kernel audit, hashing, network requests, or worker actions.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Iterable


class IndexValidationError(Exception):
    pass


def load_json(path: Path) -> dict[str, Any]:
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise IndexValidationError(f"MISSING_FILE: {path}") from exc
    except json.JSONDecodeError as exc:
        raise IndexValidationError(
            f"INVALID_JSON: {path}:{exc.lineno}:{exc.colno}: {exc.msg}"
        ) from exc
    if not isinstance(value, dict):
        raise IndexValidationError(f"TOP_LEVEL_NOT_OBJECT: {path}")
    return value


def require(condition: bool, message: str, errors: list[str]) -> None:
    if not condition:
        errors.append(message)


def unique_values(
    records: Iterable[dict[str, Any]],
    key: str,
    label: str,
    errors: list[str],
) -> set[str]:
    seen: set[str] = set()
    for record in records:
        value = record.get(key)
        require(isinstance(value, str) and bool(value), f"{label}_MISSING_{key}: {record}", errors)
        if not isinstance(value, str) or not value:
            continue
        require(value not in seen, f"DUPLICATE_{label}_{key}: {value}", errors)
        seen.add(value)
    return seen


def check_path(repo: Path, rel: str, label: str, errors: list[str]) -> None:
    require(bool(rel), f"EMPTY_PATH: {label}", errors)
    if not rel:
        return
    candidate = repo / rel
    require(candidate.exists(), f"MISSING_PATH: {label}: {rel}", errors)


def check_status(
    value: Any,
    allowed: set[str],
    label: str,
    errors: list[str],
) -> None:
    require(isinstance(value, str), f"STATUS_NOT_STRING: {label}: {value!r}", errors)
    if isinstance(value, str):
        require(value in allowed, f"UNKNOWN_STATUS: {label}: {value}", errors)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit the final validation result as JSON.",
    )
    args = parser.parse_args()

    repo = Path(__file__).resolve().parents[1]
    index_path = repo / "endpoints/PROJECT_WIDE_ENDPOINT_INDEX.json"
    roots_path = repo / "endpoints/PROJECT_WIDE_ROOT_ENDPOINTS.json"
    schema_path = repo / "endpoints/PROJECT_WIDE_ENDPOINT_INDEX.schema.json"

    errors: list[str] = []

    try:
        index = load_json(index_path)
        roots = load_json(roots_path)
        load_json(schema_path)
    except IndexValidationError as exc:
        print(f"SAFE_STOP: {exc}", file=sys.stderr)
        return 2

    require(
        index.get("schema") == "attack-on-stokes-project-wide-endpoint-index-v2",
        "WRONG_AUTHORITY_SCHEMA",
        errors,
    )
    require(
        roots.get("schema") == "attack-on-stokes-project-wide-root-endpoints-v1",
        "WRONG_ROOT_SCHEMA",
        errors,
    )
    require(index.get("project_goal") == roots.get("project_goal"), "PROJECT_GOAL_MISMATCH", errors)
    require(index.get("branch") == roots.get("branch"), "BRANCH_MISMATCH", errors)

    for rel, label in [
        (index.get("human_index", ""), "human_index"),
        (index.get("root_endpoint_index", ""), "root_endpoint_index"),
        (index.get("schema_path", ""), "schema_path"),
        (index.get("validator", ""), "validator"),
    ]:
        if isinstance(rel, str):
            check_path(repo, rel, label, errors)
        else:
            errors.append(f"PATH_NOT_STRING: {label}: {rel!r}")

    taxonomy = index.get("status_taxonomy")
    require(isinstance(taxonomy, dict), "STATUS_TAXONOMY_NOT_OBJECT", errors)
    taxonomy = taxonomy if isinstance(taxonomy, dict) else {}
    tier_values = set(taxonomy.get("mathematical_tier", []))
    evidence_values = set(taxonomy.get("evidence_stage", []))
    visibility_values = set(taxonomy.get("source_visibility", []))
    provider_values = set(taxonomy.get("provider_state", []))
    request_values = set(taxonomy.get("request_state", []))
    for label, values in [
        ("mathematical_tier", tier_values),
        ("evidence_stage", evidence_values),
        ("source_visibility", visibility_values),
        ("provider_state", provider_values),
        ("request_state", request_values),
    ]:
        require(bool(values), f"EMPTY_TAXONOMY: {label}", errors)
        require(all(isinstance(x, str) and x for x in values), f"INVALID_TAXONOMY: {label}", errors)

    global_registers = index.get("global_registers", [])
    require(isinstance(global_registers, list), "GLOBAL_REGISTERS_NOT_ARRAY", errors)
    global_registers = global_registers if isinstance(global_registers, list) else []
    unique_values(global_registers, "id", "GLOBAL_REGISTER", errors)
    global_paths: set[str] = set()
    for record in global_registers:
        if not isinstance(record, dict):
            errors.append(f"GLOBAL_REGISTER_NOT_OBJECT: {record!r}")
            continue
        path = record.get("path")
        require(isinstance(path, str) and bool(path), f"GLOBAL_REGISTER_PATH_INVALID: {record}", errors)
        if isinstance(path, str) and path:
            global_paths.add(path)
            if record.get("required") is True:
                check_path(repo, path, f"global:{record.get('id')}", errors)

    families = index.get("families", [])
    require(isinstance(families, list), "FAMILIES_NOT_ARRAY", errors)
    families = families if isinstance(families, list) else []
    family_ids = unique_values(families, "id", "FAMILY", errors)

    shared_paths = set(index.get("validation", {}).get("shared_paths", []))
    ownership: dict[str, str] = {}
    family_path_count = 0

    path_fields = (
        "owner_paths",
        "machine_registers",
        "human_registers",
        "source_roots",
        "mirrors",
    )
    for family in families:
        if not isinstance(family, dict):
            errors.append(f"FAMILY_NOT_OBJECT: {family!r}")
            continue
        family_id = family.get("id", "<missing>")
        check_status(family.get("default_tier"), tier_values, f"{family_id}.default_tier", errors)
        check_status(family.get("default_source_visibility"), visibility_values, f"{family_id}.default_source_visibility", errors)
        check_status(family.get("default_evidence"), evidence_values, f"{family_id}.default_evidence", errors)
        check_status(
            family.get("default_provider_state"),
            provider_values,
            f"{family_id}.default_provider_state",
            errors,
        )

        owner_paths = family.get("owner_paths", [])
        require(isinstance(owner_paths, list) and bool(owner_paths), f"NO_OWNER_PATHS: {family_id}", errors)

        for field in path_fields:
            values = family.get(field, [])
            require(isinstance(values, list), f"FAMILY_FIELD_NOT_ARRAY: {family_id}.{field}", errors)
            if not isinstance(values, list):
                continue
            require(len(values) == len(set(values)), f"DUPLICATE_PATH_IN_FIELD: {family_id}.{field}", errors)
            for rel in values:
                require(isinstance(rel, str) and bool(rel), f"INVALID_PATH: {family_id}.{field}: {rel!r}", errors)
                if not isinstance(rel, str) or not rel:
                    continue
                family_path_count += 1
                check_path(repo, rel, f"{family_id}.{field}", errors)

        if isinstance(owner_paths, list):
            for rel in owner_paths:
                if not isinstance(rel, str) or not rel:
                    continue
                previous = ownership.get(rel)
                allowed_shared = rel in shared_paths or rel in global_paths
                require(
                    previous is None or previous == family_id or allowed_shared,
                    f"UNDECLARED_OWNER_OVERLAP: {rel}: {previous} vs {family_id}",
                    errors,
                )
                ownership.setdefault(rel, family_id)
                all_declared = set()
                for field in path_fields:
                    values = family.get(field, [])
                    if isinstance(values, list):
                        all_declared.update(x for x in values if isinstance(x, str))
                require(rel in all_declared, f"OWNER_NOT_DECLARED_IN_FAMILY_PATHS: {family_id}: {rel}", errors)

        mirrors = set(x for x in family.get("mirrors", []) if isinstance(x, str))
        owners = set(x for x in owner_paths if isinstance(x, str)) if isinstance(owner_paths, list) else set()
        require(not mirrors.intersection(owners), f"MIRROR_IS_OWNER: {family_id}", errors)

    root_records = roots.get("roots", [])
    require(isinstance(root_records, list), "ROOTS_NOT_ARRAY", errors)
    root_records = root_records if isinstance(root_records, list) else []
    root_ids = unique_values(root_records, "id", "ROOT", errors)
    aliases: dict[str, str] = {}

    for root in root_records:
        if not isinstance(root, dict):
            errors.append(f"ROOT_NOT_OBJECT: {root!r}")
            continue
        root_id = root.get("id", "<missing>")
        family = root.get("family")
        require(family in family_ids, f"UNKNOWN_ROOT_FAMILY: {root_id}: {family}", errors)
        path = root.get("canonical_path")
        if isinstance(path, str):
            check_path(repo, path, f"root:{root_id}", errors)
        else:
            errors.append(f"ROOT_PATH_NOT_STRING: {root_id}")

        check_status(root.get("mathematical_tier"), tier_values, f"{root_id}.mathematical_tier", errors)
        check_status(root.get("source_visibility"), visibility_values, f"{root_id}.source_visibility", errors)
        check_status(root.get("evidence_stage"), evidence_values, f"{root_id}.evidence_stage", errors)
        check_status(root.get("provider_state"), provider_values, f"{root_id}.provider_state", errors)
        check_status(root.get("request_state"), request_values, f"{root_id}.request_state", errors)

        root_aliases = root.get("aliases", [])
        require(isinstance(root_aliases, list), f"ROOT_ALIASES_NOT_ARRAY: {root_id}", errors)
        if isinstance(root_aliases, list):
            for alias in root_aliases:
                require(isinstance(alias, str) and bool(alias), f"INVALID_ROOT_ALIAS: {root_id}: {alias!r}", errors)
                if not isinstance(alias, str) or not alias:
                    continue
                require(alias not in root_ids, f"ROOT_ALIAS_SHADOWS_ID: {alias}", errors)
                require(alias not in aliases, f"DUPLICATE_ROOT_ALIAS: {alias}", errors)
                aliases[alias] = root_id

    for edge in index.get("cross_family_edges", []):
        if not isinstance(edge, dict):
            errors.append(f"CROSS_EDGE_NOT_OBJECT: {edge!r}")
            continue
        for key in ("from", "to"):
            endpoint = edge.get(key)
            require(endpoint in root_ids, f"UNKNOWN_CROSS_EDGE_ENDPOINT: {key}: {endpoint}", errors)

    for mapping in index.get("supersession_map", []):
        if not isinstance(mapping, dict):
            errors.append(f"SUPERSESSION_NOT_OBJECT: {mapping!r}")
            continue
        historical = mapping.get("historical")
        if isinstance(historical, str):
            check_path(repo, historical, "supersession.historical", errors)
        else:
            errors.append(f"SUPERSESSION_HISTORICAL_NOT_STRING: {mapping!r}")
        current = mapping.get("current", [])
        require(isinstance(current, list) and bool(current), f"SUPERSESSION_CURRENT_INVALID: {mapping!r}", errors)
        if isinstance(current, list):
            for rel in current:
                if isinstance(rel, str):
                    check_path(repo, rel, "supersession.current", errors)
                else:
                    errors.append(f"SUPERSESSION_CURRENT_NOT_STRING: {rel!r}")

    result = {
        "ok": not errors,
        "families": len(family_ids),
        "root_endpoints": len(root_ids),
        "global_registers": len(global_registers),
        "family_path_references": family_path_count,
        "errors": errors,
        "lean_run": False,
        "lake_run": False,
        "kernel_audit": False,
        "hashing": False,
        "network": False,
    }

    if args.json:
        print(json.dumps(result, indent=2))
    elif errors:
        print("PROJECT_WIDE_ENDPOINT_INDEX_FAILED", file=sys.stderr)
        for error in errors:
            print(f"  - {error}", file=sys.stderr)
    else:
        print(
            "PROJECT_WIDE_ENDPOINT_INDEX_OK "
            f"families={result['families']} "
            f"roots={result['root_endpoints']} "
            f"global_registers={result['global_registers']} "
            f"path_refs={result['family_path_references']}"
        )

    return 0 if not errors else 1


if __name__ == "__main__":
    raise SystemExit(main())
