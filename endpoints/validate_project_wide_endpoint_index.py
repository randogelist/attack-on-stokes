#!/usr/bin/env python3
"""Validate the static project-wide endpoint indexes.

This validator uses only Python's standard library and repository-local reads.
It does not run Lean, Lake, a kernel audit, hashing, Git, network requests,
worker operations, compilation, or evidence promotion.
"""

from __future__ import annotations

import argparse
import json
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Any, Iterable


AUTHORITY_SCHEMA = "attack-on-stokes-project-wide-endpoint-index-v2"
ROOT_SCHEMA = "attack-on-stokes-project-wide-root-endpoints-v2"
PROJECT_GOAL = "MMSM_ALL_DIMENSIONS_BOTH_DOMAINS"
REPOSITORY = "randogelist/attack-on-stokes"

SOURCE_VISIBILITY = {"CURRENT", "PREPARED", "PAPER_ONLY", "HISTORICAL", "MIXED"}
PROVIDER_STATE = {"CLOSED", "OPEN", "MIXED", "NOT_APPLICABLE"}
REQUEST_STATE = {"NONE", "SUBMITTED", "QUEUED", "RUNNING", "FINISHED", "UNKNOWN"}
ROOT_STATUS_EXTENSIONS = {"MIXED_EVIDENCE"}


class ValidationFailure(Exception):
    pass


def load_json(path: Path) -> dict[str, Any]:
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise ValidationFailure(f"MISSING_FILE: {path}") from exc
    except json.JSONDecodeError as exc:
        raise ValidationFailure(
            f"INVALID_JSON: {path}:{exc.lineno}:{exc.colno}: {exc.msg}"
        ) from exc
    if not isinstance(value, dict):
        raise ValidationFailure(f"TOP_LEVEL_NOT_OBJECT: {path}")
    return value


def add_error(errors: list[str], condition: bool, message: str) -> None:
    if not condition:
        errors.append(message)


def require_string(value: Any, label: str, errors: list[str]) -> str | None:
    if not isinstance(value, str) or not value:
        errors.append(f"NONEMPTY_STRING_REQUIRED: {label}: {value!r}")
        return None
    return value


def require_string_list(value: Any, label: str, errors: list[str]) -> list[str]:
    if not isinstance(value, list):
        errors.append(f"STRING_ARRAY_REQUIRED: {label}: {value!r}")
        return []
    result: list[str] = []
    for i, item in enumerate(value):
        text = require_string(item, f"{label}[{i}]", errors)
        if text is not None:
            result.append(text)
    if len(result) != len(set(result)):
        errors.append(f"DUPLICATE_ARRAY_VALUE: {label}")
    return result


def unique_ids(records: Iterable[Any], label: str, errors: list[str]) -> set[str]:
    result: set[str] = set()
    for index, record in enumerate(records):
        if not isinstance(record, dict):
            errors.append(f"OBJECT_REQUIRED: {label}[{index}]: {record!r}")
            continue
        value = require_string(record.get("id"), f"{label}[{index}].id", errors)
        if value is None:
            continue
        if value in result:
            errors.append(f"DUPLICATE_ID: {label}: {value}")
        result.add(value)
    return result


def check_path(repo: Path, rel: Any, label: str, errors: list[str]) -> None:
    text = require_string(rel, label, errors)
    if text is None:
        return
    candidate = repo / text
    if not candidate.exists():
        errors.append(f"MISSING_PATH: {label}: {text}")


def check_path_list(repo: Path, value: Any, label: str, errors: list[str]) -> list[str]:
    paths = require_string_list(value, label, errors)
    for rel in paths:
        check_path(repo, rel, label, errors)
    return paths


def check_path_role_rows(
    repo: Path,
    value: Any,
    label: str,
    errors: list[str],
) -> list[str]:
    if not isinstance(value, list):
        errors.append(f"OBJECT_ARRAY_REQUIRED: {label}")
        return []
    paths: list[str] = []
    for i, row in enumerate(value):
        if not isinstance(row, dict):
            errors.append(f"OBJECT_REQUIRED: {label}[{i}]: {row!r}")
            continue
        path = require_string(row.get("path"), f"{label}[{i}].path", errors)
        require_string(row.get("role"), f"{label}[{i}].role", errors)
        if path is not None:
            paths.append(path)
            check_path(repo, path, f"{label}[{i}].path", errors)
    if len(paths) != len(set(paths)):
        errors.append(f"DUPLICATE_PATH_ROLE_ROW: {label}")
    return paths


def check_membership(value: Any, allowed: set[str], label: str, errors: list[str]) -> None:
    text = require_string(value, label, errors)
    if text is not None and text not in allowed:
        errors.append(f"UNKNOWN_ENUM_VALUE: {label}: {text}")


def detect_cycles(graph: dict[str, list[str]]) -> list[list[str]]:
    state: dict[str, int] = {}
    stack: list[str] = []
    position: dict[str, int] = {}
    cycles: list[list[str]] = []

    def visit(node: str) -> None:
        current = state.get(node, 0)
        if current == 2:
            return
        if current == 1:
            start = position[node]
            cycles.append(stack[start:] + [node])
            return
        state[node] = 1
        position[node] = len(stack)
        stack.append(node)
        for nxt in graph.get(node, []):
            visit(nxt)
        stack.pop()
        position.pop(node, None)
        state[node] = 2

    for node in graph:
        if state.get(node, 0) == 0:
            visit(node)
    return cycles


def validate_authority(
    repo: Path,
    authority: dict[str, Any],
    errors: list[str],
    warnings: list[str],
) -> tuple[set[str], set[str], set[str]]:
    add_error(errors, authority.get("schema") == AUTHORITY_SCHEMA, "WRONG_AUTHORITY_SCHEMA")
    add_error(errors, authority.get("repository") == REPOSITORY, "WRONG_REPOSITORY")
    add_error(errors, authority.get("branch") == "main", "WRONG_BRANCH")
    add_error(errors, authority.get("project_goal") == PROJECT_GOAL, "WRONG_PROJECT_GOAL")

    require_string(authority.get("version"), "authority.version", errors)
    require_string(authority.get("classification"), "authority.classification", errors)
    require_string(authority.get("indexed_source_snapshot"), "authority.indexed_source_snapshot", errors)
    check_path(repo, authority.get("human_index"), "authority.human_index", errors)
    check_path_list(repo, authority.get("tier_deltas", []), "authority.tier_deltas", errors)

    status_vocab = authority.get("status_vocabulary")
    evidence_vocab = authority.get("evidence_vocabulary")
    if not isinstance(status_vocab, dict) or not status_vocab:
        errors.append("INVALID_STATUS_VOCABULARY")
        status_vocab = {}
    if not isinstance(evidence_vocab, dict) or not evidence_vocab:
        errors.append("INVALID_EVIDENCE_VOCABULARY")
        evidence_vocab = {}
    for name, description in status_vocab.items():
        require_string(name, "status_vocabulary key", errors)
        require_string(description, f"status_vocabulary.{name}", errors)
    for name, description in evidence_vocab.items():
        require_string(name, "evidence_vocabulary key", errors)
        require_string(description, f"evidence_vocabulary.{name}", errors)

    allowed_status = set(status_vocab) | set(evidence_vocab) | ROOT_STATUS_EXTENSIONS
    allowed_evidence = set(evidence_vocab) | ROOT_STATUS_EXTENSIONS

    precedence = authority.get("authority_precedence")
    if not isinstance(precedence, list) or not precedence:
        errors.append("INVALID_AUTHORITY_PRECEDENCE")
    else:
        ranks: list[int] = []
        for i, row in enumerate(precedence):
            if not isinstance(row, dict):
                errors.append(f"OBJECT_REQUIRED: authority_precedence[{i}]")
                continue
            rank = row.get("rank")
            add_error(errors, isinstance(rank, int) and rank > 0, f"INVALID_PRECEDENCE_RANK: {rank!r}")
            if isinstance(rank, int):
                ranks.append(rank)
            require_string(row.get("surface"), f"authority_precedence[{i}].surface", errors)
            require_string(row.get("role"), f"authority_precedence[{i}].role", errors)
        if ranks != sorted(ranks) or len(ranks) != len(set(ranks)):
            errors.append("PRECEDENCE_RANKS_NOT_STRICTLY_ORDERED")

    check_path_role_rows(repo, authority.get("global_registers"), "global_registers", errors)
    check_path_role_rows(repo, authority.get("operational_surfaces", []), "operational_surfaces", errors)
    check_path_role_rows(repo, authority.get("historical_surfaces", []), "historical_surfaces", errors)

    families = authority.get("families")
    if not isinstance(families, list):
        errors.append("FAMILIES_NOT_ARRAY")
        families = []
    family_ids = unique_ids(families, "families", errors)

    path_owners: defaultdict[str, list[str]] = defaultdict(list)
    for i, family in enumerate(families):
        if not isinstance(family, dict):
            continue
        family_id = family.get("id", f"families[{i}]")
        require_string(family.get("name"), f"family.{family_id}.name", errors)
        statuses = require_string_list(
            family.get("status_surface"),
            f"family.{family_id}.status_surface",
            errors,
        )
        for status in statuses:
            if status not in allowed_status:
                errors.append(f"UNKNOWN_FAMILY_STATUS: {family_id}: {status}")

        canonical = check_path_list(
            repo,
            family.get("canonical_registers"),
            f"family.{family_id}.canonical_registers",
            errors,
        )
        sources = check_path_list(
            repo,
            family.get("source_roots"),
            f"family.{family_id}.source_roots",
            errors,
        )
        if not canonical:
            errors.append(f"FAMILY_WITHOUT_CANONICAL_REGISTER: {family_id}")
        for rel in canonical + sources:
            path_owners[rel].append(str(family_id))

        semantic = family.get("semantic_roots", {})
        if semantic is not None and not isinstance(semantic, dict):
            errors.append(f"SEMANTIC_ROOTS_NOT_OBJECT: {family_id}")
        elif isinstance(semantic, dict):
            for key, value in semantic.items():
                check_path_list(repo, value, f"family.{family_id}.semantic_roots.{key}", errors)

        require_string(family.get("anti_inference"), f"family.{family_id}.anti_inference", errors)

    overlaps = {path: owners for path, owners in path_owners.items() if len(set(owners)) > 1}
    for path, owners in sorted(overlaps.items()):
        warnings.append(f"SHARED_FAMILY_PATH: {path}: {sorted(set(owners))}")

    coverage = authority.get("coverage")
    if isinstance(coverage, dict):
        claimed = coverage.get("package_families")
        if isinstance(claimed, int) and claimed != len(family_ids):
            warnings.append(
                f"COVERAGE_FAMILY_COUNT_DRIFT: claimed={claimed} actual={len(family_ids)}"
            )
    else:
        errors.append("COVERAGE_NOT_OBJECT")

    for label in ("evidence_boundary", "indexing_policy", "refresh_contract", "non_promotion"):
        if label not in authority:
            errors.append(f"MISSING_AUTHORITY_FIELD: {label}")

    return family_ids, allowed_status, allowed_evidence


def validate_roots(
    repo: Path,
    roots_doc: dict[str, Any],
    family_ids: set[str],
    allowed_status: set[str],
    allowed_evidence: set[str],
    errors: list[str],
    warnings: list[str],
) -> tuple[set[str], Counter[str]]:
    add_error(errors, roots_doc.get("schema") == ROOT_SCHEMA, "WRONG_ROOT_SCHEMA")
    add_error(errors, roots_doc.get("repository") == REPOSITORY, "ROOT_WRONG_REPOSITORY")
    add_error(errors, roots_doc.get("branch") == "main", "ROOT_WRONG_BRANCH")
    add_error(errors, roots_doc.get("project_goal") == PROJECT_GOAL, "ROOT_WRONG_PROJECT_GOAL")
    require_string(roots_doc.get("version"), "roots.version", errors)
    require_string(roots_doc.get("indexed_source_snapshot"), "roots.indexed_source_snapshot", errors)
    check_path(repo, roots_doc.get("authority_index"), "roots.authority_index", errors)

    roots = roots_doc.get("roots")
    if not isinstance(roots, list):
        errors.append("ROOTS_NOT_ARRAY")
        roots = []
    root_ids = unique_ids(roots, "roots", errors)
    family_counts: Counter[str] = Counter()
    alias_owner: dict[str, str] = {}
    dependency_graph: dict[str, list[str]] = {}
    main_goals: list[str] = []

    for i, root in enumerate(roots):
        if not isinstance(root, dict):
            continue
        root_id = str(root.get("id", f"roots[{i}]"))
        require_string(root.get("title"), f"root.{root_id}.title", errors)
        family = require_string(root.get("family"), f"root.{root_id}.family", errors)
        if family is not None:
            family_counts[family] += 1
            if family not in family_ids:
                errors.append(f"UNKNOWN_ROOT_FAMILY: {root_id}: {family}")
        require_string(root.get("kind"), f"root.{root_id}.kind", errors)
        check_path(repo, root.get("canonical_path"), f"root.{root_id}.canonical_path", errors)

        binding = root.get("declaration_binding")
        if binding not in {"literal", "register_summary"}:
            errors.append(f"INVALID_DECLARATION_BINDING: {root_id}: {binding!r}")
        declaration = root.get("declaration")
        if binding == "literal" and (not isinstance(declaration, str) or not declaration):
            errors.append(f"LITERAL_ROOT_WITHOUT_DECLARATION: {root_id}")
        if declaration is not None and not isinstance(declaration, str):
            errors.append(f"INVALID_DECLARATION: {root_id}: {declaration!r}")

        statuses = require_string_list(
            root.get("status_surface"),
            f"root.{root_id}.status_surface",
            errors,
        )
        for status in statuses:
            if status not in allowed_status:
                errors.append(f"UNKNOWN_ROOT_STATUS: {root_id}: {status}")

        evidence = require_string(root.get("evidence_stage"), f"root.{root_id}.evidence_stage", errors)
        if evidence is not None and evidence not in allowed_evidence:
            errors.append(f"UNKNOWN_ROOT_EVIDENCE: {root_id}: {evidence}")
        check_membership(
            root.get("source_visibility"),
            SOURCE_VISIBILITY,
            f"root.{root_id}.source_visibility",
            errors,
        )
        check_membership(
            root.get("provider_state"),
            PROVIDER_STATE,
            f"root.{root_id}.provider_state",
            errors,
        )
        check_membership(
            root.get("request_state"),
            REQUEST_STATE,
            f"root.{root_id}.request_state",
            errors,
        )

        if root.get("main_project_goal") is True:
            main_goals.append(root_id)
        elif root.get("main_project_goal") is not False:
            errors.append(f"MAIN_PROJECT_GOAL_NOT_BOOLEAN: {root_id}")

        require_string(root.get("summary"), f"root.{root_id}.summary", errors)
        dependencies = require_string_list(
            root.get("depends_on_roots"),
            f"root.{root_id}.depends_on_roots",
            errors,
        )
        dependency_graph[root_id] = dependencies
        require_string_list(root.get("open_conditions"), f"root.{root_id}.open_conditions", errors)
        aliases = require_string_list(root.get("aliases"), f"root.{root_id}.aliases", errors)
        require_string_list(root.get("notes"), f"root.{root_id}.notes", errors)

        for alias in aliases:
            if alias in root_ids:
                errors.append(f"ROOT_ALIAS_SHADOWS_ID: {alias}")
            if alias in alias_owner:
                errors.append(f"DUPLICATE_ROOT_ALIAS: {alias}: {alias_owner[alias]} and {root_id}")
            alias_owner[alias] = root_id

        provider = root.get("provider_state")
        request = root.get("request_state")
        if provider == "CLOSED" and any(s in statuses for s in ("WA-OPEN", "WX-OPEN", "NATIVE-OPEN")):
            errors.append(f"CLOSED_PROVIDER_WITH_OPEN_STATUS: {root_id}")
        if "CERTIFIED" in statuses and evidence != "CERTIFIED_EXACT_REVISION":
            errors.append(f"CERTIFIED_STATUS_WITHOUT_CERTIFIED_EVIDENCE: {root_id}")
        if evidence in {"CERTIFIED_EXACT_REVISION", "WORK_PASS_EXACT_REVISION"} and request != "FINISHED":
            errors.append(f"EXACT_EVIDENCE_WITHOUT_FINISHED_REQUEST: {root_id}")

    for root_id, dependencies in dependency_graph.items():
        for dependency in dependencies:
            if dependency not in root_ids:
                errors.append(f"UNKNOWN_ROOT_DEPENDENCY: {root_id}: {dependency}")
    for cycle in detect_cycles(dependency_graph):
        errors.append(f"ROOT_DEPENDENCY_CYCLE: {' -> '.join(cycle)}")

    if main_goals != ["MMSM-ALL"]:
        errors.append(f"WRONG_MAIN_PROJECT_GOAL_ROOTS: {main_goals}")

    for family_id in sorted(family_ids):
        if family_counts[family_id] == 0:
            errors.append(f"FAMILY_WITHOUT_PRINCIPAL_ROOT: {family_id}")
    unknown_counted = set(family_counts) - family_ids
    if unknown_counted:
        warnings.append(f"ROOT_COUNTS_FOR_UNKNOWN_FAMILIES: {sorted(unknown_counted)}")

    return root_ids, family_counts


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Emit a JSON result.")
    args = parser.parse_args()

    repo = Path(__file__).resolve().parents[1]
    authority_path = repo / "endpoints/PROJECT_WIDE_ENDPOINT_INDEX.json"
    roots_path = repo / "endpoints/PROJECT_WIDE_ROOT_ENDPOINTS.json"
    schema_path = repo / "endpoints/PROJECT_WIDE_ENDPOINT_INDEX.schema.json"

    try:
        authority = load_json(authority_path)
        roots_doc = load_json(roots_path)
        schema_doc = load_json(schema_path)
    except ValidationFailure as exc:
        print(f"SAFE_STOP: {exc}", file=sys.stderr)
        return 2

    errors: list[str] = []
    warnings: list[str] = []
    add_error(
        errors,
        schema_doc.get("$id") == "PROJECT_WIDE_ENDPOINT_INDEX.schema.json",
        "WRONG_SCHEMA_DOCUMENT_ID",
    )

    family_ids, allowed_status, allowed_evidence = validate_authority(
        repo, authority, errors, warnings
    )
    root_ids, family_counts = validate_roots(
        repo,
        roots_doc,
        family_ids,
        allowed_status,
        allowed_evidence,
        errors,
        warnings,
    )

    result = {
        "ok": not errors,
        "authority_version": authority.get("version"),
        "root_inventory_version": roots_doc.get("version"),
        "families": len(family_ids),
        "principal_roots": len(root_ids),
        "family_root_counts": dict(sorted(family_counts.items())),
        "warnings": warnings,
        "errors": errors,
        "execution": {
            "lean": false,
            "lake": false,
            "kernel_audit": false,
            "hashing": false,
            "git": false,
            "network": false
        }
    }

    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    elif errors:
        print("PROJECT_WIDE_ENDPOINT_INDEX_FAILED", file=sys.stderr)
        for error in errors:
            print(f"  ERROR: {error}", file=sys.stderr)
        for warning in warnings:
            print(f"  WARNING: {warning}", file=sys.stderr)
    else:
        print(
            "PROJECT_WIDE_ENDPOINT_INDEX_OK "
            f"families={len(family_ids)} roots={len(root_ids)} "
            f"warnings={len(warnings)}"
        )
        for warning in warnings:
            print(f"  WARNING: {warning}")

    return 0 if not errors else 1


if __name__ == "__main__":
    raise SystemExit(main())
