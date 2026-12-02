#!/usr/bin/env python3
"""Prepare bridge work packets from local source text. Requires only Python 3.8+."""

import argparse
from collections import Counter
from concurrent.futures import Future, ThreadPoolExecutor
import json
import os
from pathlib import Path, PurePosixPath
import re
import sys
import tempfile
from threading import Lock


WORKFLOW = Path(__file__).resolve().parent
REPO = WORKFLOW.parent
SCOPE = "LOCAL_STATIC_PREPARATION"
JOB_FIELDS = ("id", "name", "group", "required", "registered_output", "hypotheses", "derivation", "remaining")
HEADER = re.compile(
    r"(?<![\w.])(?:theorem|lemma|def|abbrev|structure|class|axiom|inductive|opaque|instance)"
    r"\s+([^\s:({\[⦃]+)"
)


def read_json(path):
    with path.open(encoding="utf-8") as stream:
        return json.load(stream)


def relative_source(raw):
    if not isinstance(raw, str) or not raw or "\\" in raw or ":" in raw:
        raise ValueError(f"invalid repository-relative source path: {raw!r}")
    path = PurePosixPath(raw)
    if path.is_absolute() or ".." in path.parts or not path.parts:
        raise ValueError(f"invalid repository-relative source path: {raw!r}")
    return Path(*path.parts)


def validate_prerequisites(key, dependencies):
    if not isinstance(dependencies, list) or not all(isinstance(dep, str) for dep in dependencies):
        raise ValueError(f"{key}: prerequisites must be a list of IDs")
    if len(dependencies) != len(set(dependencies)):
        raise ValueError(f"{key}: duplicate prerequisite")


def load_plan():
    plan = read_json(WORKFLOW / "plan.json")
    canonical = plan["source_register"]
    register = read_json(REPO / relative_source(canonical))
    sources = [(canonical, register["rows"])]
    overrides = {}
    join_notes = {}
    previous_stages = {}
    if "subbridge_register" in plan:
        source = plan["subbridge_register"]
        graph = read_json(REPO / relative_source(source))
        if (not isinstance(graph, dict) or not isinstance(graph.get("jobs"), list)
                or not isinstance(graph.get("dependencies"), dict)):
            raise ValueError("the subbridge register needs a jobs list and dependencies object")
        sources.append((source, graph["jobs"]))
        overrides = graph["dependencies"]
        join_notes = graph.get("join_notes", {})
        if not isinstance(join_notes, dict):
            raise ValueError("the subbridge register join_notes must be an object")
        previous_stages = graph.get("previous_stages", {})
        if not isinstance(previous_stages, dict):
            raise ValueError("the subbridge register previous_stages must be an object")

    rows = {}
    for source, entries in sources:
        for row in entries:
            key = row["id"]
            if not isinstance(key, str) or not re.fullmatch(r"[A-Za-z][A-Za-z0-9.-]*", key) or key in rows:
                raise ValueError(f"invalid or duplicate register ID: {key!r}")
            for field in ("name", "group", "registered_output", "hypotheses", "derivation", "remaining"):
                if not isinstance(row.get(field), str) or not row[field].strip():
                    raise ValueError(f"{key}: missing text for {field}")
            validate_prerequisites(key, row.get("prerequisites"))
            if not isinstance(row.get("required"), bool) or not isinstance(row.get("anchors"), list) or not row["anchors"]:
                raise ValueError(f"{key}: invalid required flag or source anchors")
            for anchor in row["anchors"]:
                relative_source(anchor["path"])
                if type(anchor["line"]) is not int or anchor["line"] < 1:
                    raise ValueError(f"{key}: invalid source line {anchor['line']!r}")
                for field in ("declaration", "url", "attachment"):
                    if not isinstance(anchor.get(field), str) or not anchor[field].strip():
                        raise ValueError(f"{key}: missing anchor {field}")
            rows[key] = dict(row, job_register=source, previous_stage=None)
    if not rows:
        raise ValueError("the bridge register has no rows")
    for key, dependencies in overrides.items():
        if key not in rows or rows[key]["job_register"] != canonical:
            raise ValueError(f"unknown canonical prerequisite override: {key!r}")
        validate_prerequisites(key, dependencies)
        rows[key]["prerequisites"] = dependencies
    for key, note in join_notes.items():
        if key not in rows or rows[key]["job_register"] != canonical:
            raise ValueError(f"unknown canonical join note: {key!r}")
        if not isinstance(note, str) or not note.strip():
            raise ValueError(f"{key}: expected a nonempty join note")
        rows[key]["join_note"] = note
    for key, old_stage in previous_stages.items():
        if key not in rows or rows[key]["job_register"] != canonical:
            raise ValueError(f"unknown canonical previous stage: {key!r}")
        if type(old_stage) is not int or old_stage < 1:
            raise ValueError(f"{key}: previous stage must be a positive integer")
        rows[key]["previous_stage"] = old_stage

    stages = {}
    for number, stage in enumerate(plan["stages"], 1):
        if type(stage["stage"]) is not int or stage["stage"] != number:
            raise ValueError("stage numbers must be consecutive, starting at 1")
        jobs = stage["jobs"]
        if not isinstance(jobs, list) or not jobs:
            raise ValueError(f"stage {number} has no job list")
        for key in jobs:
            if key not in rows or key in stages:
                raise ValueError(f"stage {number}: unknown or repeated job {key!r}")
            stages[key] = number
    if set(rows) != set(stages):
        raise ValueError(f"unscheduled register IDs: {', '.join(sorted(set(rows) - set(stages)))}")
    for key, row in rows.items():
        for dep in row["prerequisites"]:
            if dep not in stages or stages[dep] >= stages[key]:
                raise ValueError(f"{key}: prerequisite {dep!r} must occur in an earlier stage")
    if "subspine_directory" in plan:
        directory = REPO / relative_source(plan["subspine_directory"])
        for key, row in rows.items():
            source = directory / (key + ".md")
            title, _, body = source.read_text(encoding="utf-8").partition("\n")
            if not title.startswith(f"# {key} · ") or not body.strip():
                raise ValueError(f"{key}: missing title or derivation in {source}")
            row["subspine"] = body.strip()

    if "cutout_endpoint_register" in plan:
        from cutout_endpoints import register_subspines

        directory = REPO / relative_source(plan["subspine_directory"])
        register = read_json(REPO / relative_source(plan["cutout_endpoint_register"]))
        register_subspines(register, rows, directory)

    # Record the effective upstream graph so that even a later standalone invocation
    # can detect a changed ancestral join after that ancestor has already rerun.
    for key in stages:
        dependencies = rows[key]["prerequisites"]
        graph = {key: dependencies}
        for dep in dependencies:
            graph.update(rows[dep]["prerequisite_graph"])
        rows[key]["prerequisite_graph"] = graph
        if "subspine" in rows[key]:
            rows[key]["construction_inputs"] = {job: rows[job]["subspine"] for job in graph}
    return plan, rows, stages


def visible_source_lines(text):
    """Mask Lean comments (including nested blocks) and strings; retain line numbers."""
    depth = 0
    in_string = False
    for line in text.splitlines():
        chars = []
        i = 0
        while i < len(line):
            pair = line[i:i + 2]
            char = line[i]
            if depth:
                if pair == "/-":
                    depth += 1
                    i += 2
                elif pair == "-/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif in_string:
                if char == '"':
                    in_string = False
                i += 2 if char == "\\" else 1
            elif pair == "--":
                break
            elif pair == "/-":
                depth = 1
                chars.append(" ")
                i += 2
            elif char == '"':
                in_string = True
                chars.append(" ")
                i += 1
            else:
                chars.append(char)
                i += 1
        yield "".join(chars)


class SourceCache:
    def __init__(self):
        self.lock = Lock()
        self.files = {}

    def get(self, path):
        # One reader per path, including when several jobs first encounter it together.
        with self.lock:
            future = self.files.get(path)
            if future is None:
                future = Future()
                self.files[path] = future
                first = True
            else:
                first = False
        if first:
            try:
                source = path.read_text(encoding="utf-8-sig")
                headers = {n: tuple(HEADER.findall(line))
                           for n, line in enumerate(visible_source_lines(source), 1)
                           if HEADER.search(line)}
                future.set_result((source.splitlines(), headers))
            except FileNotFoundError:
                future.set_result(None)
            except Exception as exc:
                future.set_exception(exc)
        return future.result()


def check_anchor(anchor, cache, mathlib):
    relative = relative_source(anchor["path"])
    root = mathlib if anchor["attachment"] == "pinned_mathlib" else REPO
    local = root / relative
    check = dict(anchor, local_path=str(local))
    try:
        source = cache.get(local)
    except (OSError, UnicodeError) as exc:
        return dict(check, status="io_error", detail=str(exc))
    if source is None:
        status = "missing_cutout" if anchor.get("required_cutout") else "unavailable"
        return dict(check, status=status, detail="Source file is absent in this local checkout.")
    lines, headers = source
    number, name = anchor["line"], anchor["declaration"]
    if name in headers.get(number, ()):
        return dict(check, status="checked", header=lines[number - 1].strip())
    other = [n for n, names in headers.items() if name in names]
    return dict(check, status="mismatch", actual_line=lines[number - 1].strip() if number <= len(lines) else None,
                found_at_lines=other, detail="Expected declaration header is absent at the registered line.")


def readback_problem(checks):
    for anchor in checks:
        if anchor["status"] in ("missing_cutout", "mismatch", "io_error"):
            return f"{anchor['status']}: {anchor['path']}:{anchor['line']} ({anchor['declaration']})"
    return None


def write_atomic(path, contents):
    tmp = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", newline="\n", dir=path.parent,
                                         delete=False) as stream:
            tmp = Path(stream.name)
            stream.write(contents)
        tmp.replace(path)
    finally:
        if tmp is not None and tmp.exists():
            tmp.unlink()


def write_json(path, data):
    write_atomic(path, json.dumps(data, ensure_ascii=False, indent=2) + "\n")


def file_link(path, directory):
    try:
        return Path(os.path.relpath(path, directory)).as_posix()
    except ValueError:  # Windows drive roots differ.
        return path.resolve().as_uri()


def markdown(packet):
    parts = [f"# {packet['id']} · {packet['name']}", "", f"Scope: {SCOPE}.",
             "Source readback compares declaration text with the cited lines. The verification field records compiler status.",
             "", f"[Job sheet](<{packet['job_sheet']}>) · [Working notes](notes.md)"]
    for title, field in (("Target", "registered_output"), ("Hypotheses", "hypotheses"),
                         ("Derivation to work through", "derivation"), ("Outstanding mathematical work", "remaining")):
        parts.extend(["", "## " + title, "", packet[field]])
    if packet.get("construction_inputs"):
        parts.extend(["", "## B-Tier subspine", "", packet["construction_inputs"][packet["id"]]])
    if packet.get("join_note"):
        parts.extend(["", "## Effective assembly", "", packet["join_note"]])
    parts.extend(["", "## Prerequisite packets", ""])
    if packet["blocked_by"]:
        parts.append("Unresolved earlier jobs: " + ", ".join(packet["blocked_by"]) + ".")
    if not packet["prerequisite_packets"]:
        parts.append("No registered prerequisites.")
    for dep in packet["prerequisite_packets"]:
        availability = "packet present" if dep["present_at_preparation"] else "packet not found"
        parts.append(f"- [{dep['id']}](<{dep['packet']}>) ({availability}); [job sheet](<{dep['job_sheet']}>).")
        for field in ("worker", "notes"):
            label = f"{field} available" if dep[field + "_present"] else f"{field} absent"
            parts.append(f"  [{label}](<{dep[field]}>)")
    parts.extend(["", "## Local source readback", ""])
    for anchor in packet["anchor_readback"]:
        parts.append(f"- **{anchor['status']}** · `{anchor['declaration']}` at "
                     f"[`{anchor['path']}:{anchor['line']}`]({anchor['url']})")
        if "header" in anchor:
            parts.append("  " + anchor["header"].replace("\n", " "))
        else:
            parts.append("  " + anchor["detail"])
        if anchor.get("found_at_lines"):
            parts.append("  Other local declaration lines: " + ", ".join(map(str, anchor["found_at_lines"])))
    return "\n".join(parts) + "\n"


def current_assignment(previous, row, plan, stages, sheet_text):
    if not isinstance(previous, dict):
        return False
    links = previous.get("prerequisite_packets")
    if not isinstance(links, list) or not all(isinstance(link, dict) for link in links):
        return False
    anchors = previous.get("anchor_readback")
    if not isinstance(anchors, list) or len(anchors) != len(row["anchors"]):
        return False
    if not all(isinstance(old, dict) and all(old.get(k) == v for k, v in anchor.items())
               for old, anchor in zip(anchors, row["anchors"])):
        return False
    expected = [(dep, stages[dep]) for dep in row["prerequisites"]]
    return ([(link.get("id"), link.get("stage")) for link in links] == expected
            and all(previous.get(field) == row[field] for field in JOB_FIELDS)
            and previous.get("plan_source_snapshot") == plan.get("source_snapshot")
            and previous.get("source_register") == plan["source_register"]
            and previous.get("job_register") == row["job_register"]
            and previous.get("prerequisite_graph") == row["prerequisite_graph"]
            and previous.get("join_note") == row.get("join_note")
            and previous.get("lean_handoff") == row.get("lean_handoff")
            and previous.get("construction_inputs") == row.get("construction_inputs")
            and previous.get("subbridge_register") == plan.get("subbridge_register")
            and previous.get("job_sheet_text") == sheet_text)


def initialize_notes(directory, key, out, stage, previous_stage):
    destination = directory / "notes.md"
    if destination.exists():
        return
    contents = (f"# {key} · Working notes\n\n[Preparation packet](packet.md)\n\n"
                "## Mathematical work\n\n## Remaining hypotheses\n\n## Evidence references\n").encode("utf-8")
    if previous_stage is not None and previous_stage != stage:
        try:
            contents = (out / f"stage_{previous_stage}" / key / "notes.md").read_bytes()
        except FileNotFoundError:
            pass
    try:
        notes = destination.open("xb")
    except FileExistsError:
        return
    try:
        with notes:
            notes.write(contents)
    except OSError:
        destination.unlink(missing_ok=True)
        raise


def prepare(key, rows, stages, out, mathlib, cache, plan, states, blocked_by):
    row = rows[key]
    stage = stages[key]
    stage_dir = f"stage_{stage}"
    job_sheet = WORKFLOW / stage_dir / (key + ".txt")
    sheet_text = job_sheet.read_text(encoding="utf-8")
    if not sheet_text.strip():
        raise ValueError(f"empty job sheet: {job_sheet}")
    directory = out / stage_dir / key
    directory.mkdir(parents=True, exist_ok=True)
    links = []
    for dep in row["prerequisites"]:
        prefix = f"stage_{stages[dep]}"
        packet = out / prefix / dep / "packet.md"
        worker = packet.with_name("worker.md")
        notes = packet.with_name("notes.md")
        usable = states[dep].get("worker_output_valid") is True
        links.append(dict(id=dep, stage=stages[dep], packet=file_link(packet, directory),
                          present_at_preparation=packet.is_file(),
                          worker=file_link(worker, directory), worker_present=worker.is_file() and usable,
                          notes=file_link(notes, directory), notes_present=notes.is_file(),
                          job_sheet=file_link(WORKFLOW / prefix / (dep + ".txt"), directory)))
    checks = [check_anchor(anchor, cache, mathlib) for anchor in row["anchors"]]
    totals = dict(Counter(anchor["status"] for anchor in checks))
    packet = {field: row[field] for field in JOB_FIELDS}
    packet.update(stage=stage, scope=SCOPE, verification="NOT_RUN",
                  plan_source_snapshot=plan.get("source_snapshot"), source_register=plan["source_register"],
                  job_register=row["job_register"], subbridge_register=plan.get("subbridge_register"),
                  job_sheet=file_link(job_sheet, directory), job_sheet_text=sheet_text,
                  prerequisite_packets=links, prerequisite_graph=row["prerequisite_graph"],
                  join_note=row.get("join_note"), blocked_by=blocked_by,
                  anchor_readback=checks, readback_counts=totals)
    if "cutout_endpoint_chain" in row:
        packet["cutout_endpoint_register"] = plan["cutout_endpoint_register"]
        packet["cutout_endpoint_chain"] = row["cutout_endpoint_chain"]
        packet["lean_handoff"] = row["lean_handoff"]
    if "construction_inputs" in row:
        packet["construction_inputs"] = row["construction_inputs"]
    same = False
    if states[key].get("worker_output_valid"):
        try:
            previous = read_json(directory / "packet.json")
        except FileNotFoundError:
            previous = {}
        same = (current_assignment(previous, row, plan, stages, sheet_text)
                and packet["anchor_readback"] == previous.get("anchor_readback"))
    write_json(directory / "packet.json", packet)
    write_atomic(directory / "packet.md", markdown(packet))
    initialize_notes(directory, key, out, stage, row["previous_stage"])
    return totals, same, readback_problem(checks)


def run_worker(key, command, out, rows, stages):
    from text_worker import run_text_worker
    prefix = f"stage_{stages[key]}"
    directory = out / prefix / key
    upstream = [out / f"stage_{stages[dep]}" / dep for dep in rows[key]["prerequisites"]]
    return run_text_worker(command, directory, WORKFLOW / prefix / (key + ".txt"), upstream)


def load_states(out, stages, rows, plan):
    states = {}
    for key, stage in stages.items():
        path = out / f"stage_{stage}" / key / "status.json"
        try:
            status = read_json(path)
            if (not isinstance(status, dict) or status.get("id") != key
                    or status.get("worker_state") not in {"not_run", "succeeded", "failed", "blocked",
                                                         "stale", "running", "readback_failed", "status_error"}):
                raise ValueError(f"invalid status for {key}")
            if status.get("worker_state") == "succeeded":
                previous = read_json(path.with_name("packet.json")) if path.with_name("packet.json").is_file() else {}
                sheet = WORKFLOW / f"stage_{stage}" / (key + ".txt")
                if (status.get("worker_output_valid") is not True or not path.with_name("worker.md").is_file()
                        or not sheet.is_file()
                        or not current_assignment(previous, rows[key], plan, stages, sheet.read_text(encoding="utf-8"))):
                    status = {"worker_state": "stale", "worker_output_valid": False}
            states[key] = status
        except FileNotFoundError:
            states[key] = {"worker_state": "not_run", "worker_output_valid": False}
        except (ValueError, OSError) as exc:
            states[key] = {"worker_state": "status_error", "worker_output_valid": False, "error": str(exc)}
    return states


def preflight_cached_cutouts(selected, rows, states, stages, out, cache, mathlib):
    # A standalone worker can consume a saved prerequisite without rerunning its stage.
    selected_ids = {key for _, jobs in selected for key in jobs}
    handed_off = {dep for key in selected_ids for dep in rows[key]["prerequisites"]
                  if dep not in selected_ids and states[dep]["worker_state"] == "succeeded"}
    ancestors = {dep for key in handed_off for dep in rows[key]["prerequisite_graph"]}
    for key in sorted(ancestors - selected_ids):
        if states[key]["worker_state"] != "succeeded":
            continue
        path = out / f"stage_{stages[key]}" / key / "packet.json"
        problem = None
        try:
            previous = read_json(path)["anchor_readback"]
            for i, anchor in enumerate(rows[key]["anchors"]):
                if not anchor.get("required_cutout"):
                    continue
                current = check_anchor(anchor, cache, mathlib)
                problem = readback_problem([current])
                if not problem and current.get("header") != previous[i].get("header"):
                    problem = f"changed cutout header: {anchor['path']}:{anchor['line']} ({anchor['declaration']})"
                if problem:
                    break
        except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError) as exc:
            problem = f"unreadable cached packet {path}: {exc}"
        if problem:
            states[key] = dict(worker_state="stale", worker_output_valid=False,
                               cutout_handoff_error=problem)


def upstream_blockers(key, rows, states):
    """Scan all ancestors, including unscheduled ones on a standalone invocation."""
    pending = list(rows[key]["prerequisites"])
    seen = set()
    blockers = set()
    while pending:
        dep = pending.pop()
        if dep in seen:
            continue
        seen.add(dep)
        if states[dep]["worker_state"] not in ("not_run", "succeeded"):
            blockers.add(dep)
        pending.extend(rows[dep]["prerequisites"])
    return sorted(blockers)


def save_state(key, state, result, states, out, stages):
    status = dict(id=key, scope=SCOPE, verification="NOT_RUN", worker_state=state,
                  worker_output_valid=state == "succeeded", action=result["action"],
                  blocked_by=result.get("blocked_by", []))
    for field in ("error", "worker_error"):
        if field in result:
            status[field] = result[field]
    directory = out / f"stage_{stages[key]}" / key
    try:
        directory.mkdir(parents=True, exist_ok=True)
        write_json(directory / "status.json", status)
    except OSError as exc:
        result["error"] = f"could not persist job status: {exc}"
        status.update(worker_state="status_error", worker_output_valid=False)
    states[key] = status
    result["worker_state"] = status["worker_state"]
    result["worker_output_valid"] = status["worker_output_valid"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="validate and list the plan without writing")
    parser.add_argument("--stage", type=int, help="prepare this stage alone, without replaying prerequisites")
    parser.add_argument("--bridge", help="prepare only this bridge, without replaying prerequisites")
    parser.add_argument("--jobs", type=int, default=16, help="maximum concurrent jobs per stage (default 16)")
    parser.add_argument("--out", type=Path, default=WORKFLOW / "workspace", help="output workspace")
    parser.add_argument("--mathlib-src", type=Path, help="local mathlib checkout containing Mathlib/")
    parser.add_argument("--worker", nargs=argparse.REMAINDER, metavar="ARGV",
                        help="run this local text worker after stage readback; pass its argv last")
    argv = sys.argv[1:]
    if "--worker" in argv:
        start = argv.index("--worker") + 1
        if argv[start:start + 1] == ["--"]:
            del argv[start]
    args = parser.parse_args(argv)
    if args.worker is not None and not args.worker:
        parser.error("--worker requires an executable and optional arguments")
    if args.list and args.worker:
        parser.error("use --list for planning or --worker for execution")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    plan, rows, stages = load_plan()
    if args.stage is not None and args.stage not in stages.values():
        parser.error(f"unknown stage {args.stage}")
    if args.bridge is not None and args.bridge not in stages:
        parser.error(f"unknown bridge {args.bridge}")
    if args.stage is not None and args.bridge and stages[args.bridge] != args.stage:
        parser.error(f"{args.bridge} belongs to stage {stages[args.bridge]}")
    selected = [(s["stage"], [k for k in s["jobs"] if not args.bridge or k == args.bridge])
                for s in plan["stages"] if args.stage is None or s["stage"] == args.stage]
    selected = [(n, jobs) for n, jobs in selected if jobs]
    if args.list:
        for n, jobs in selected:
            print(f"Stage {n}: {', '.join(jobs)}")
        if "subbridge_register" in plan:
            canonical_count = sum(row["job_register"] == plan["source_register"] for row in rows.values())
            print(f"Validated {len(rows)} jobs ({canonical_count} canonical, {len(rows) - canonical_count} "
                  f"dimensional) across {len(plan['stages'])} stages.")
        else:
            print(f"Validated {len(rows)} registered bridges across {len(plan['stages'])} stages.")
        return 0
    out = args.out.resolve()
    mathlib = (args.mathlib_src or REPO / ".lake" / "packages" / "mathlib").resolve()
    print(f"{SCOPE} · {out}")
    if args.stage is not None or args.bridge:
        print("Only the selected jobs run. Earlier prerequisite packets are linked if available;"
              " missing packets or worker notes do not prevent independent preparation.")
    cache = SourceCache()
    states = load_states(out, stages, rows, plan)
    if args.worker and "cutout_endpoint_register" in plan:
        preflight_cached_cutouts(selected, rows, states, stages, out, cache, mathlib)
    failed = False
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for n, jobs in selected:
            blockers = {key: upstream_blockers(key, rows, states) for key in jobs}
            pending = {key: pool.submit(prepare, key, rows, stages, out, mathlib, cache, plan,
                                        states, blockers[key]) for key in jobs}
            # Complete static readback for the whole stage before dispatching its eligible workers.
            results = {}
            totals = Counter()
            eligible = []
            for key, future in pending.items():
                result = {"blocked_by": blockers[key], "action": "text_worker" if args.worker else "preparation"}
                results[key] = result
                try:
                    counts, same, readback_error = future.result()
                    totals.update(counts)
                    result["readback_counts"] = counts
                    if readback_error:
                        raise ValueError(readback_error)
                except (OSError, ValueError) as exc:
                    result["error"] = str(exc)
                    save_state(key, "readback_failed", result, states, out, stages)
                    continue
                if blockers[key]:
                    details = {dep: states[dep]["cutout_handoff_error"] for dep in blockers[key]
                               if "cutout_handoff_error" in states[dep]}
                    if details:
                        result["cutout_handoff_errors"] = details
                    save_state(key, "blocked", result, states, out, stages)
                elif args.worker:
                    save_state(key, "running", result, states, out, stages)
                    if "error" not in result:
                        eligible.append(key)
                else:
                    previous = states[key]["worker_state"]
                    if previous == "succeeded" and not same:
                        previous = "stale"
                    if previous == "readback_failed":
                        old_output = out / f"stage_{n}" / key / "worker.md"
                        previous = "stale" if old_output.is_file() else "not_run"
                    if previous == "blocked":
                        previous = "stale"  # Earlier blocked output still needs a new worker attempt.
                    if previous == "status_error":
                        result["error"] = states[key].get("error", "earlier job status could not be read")
                    if "worker_error" in states[key]:
                        result["worker_error"] = states[key]["worker_error"]
                    save_state(key, previous, result, states, out, stages)
            work = {key: pool.submit(run_worker, key, args.worker, out, rows, stages) for key in eligible}
            for key, future in work.items():
                result = results[key]
                try:
                    future.result()
                    save_state(key, "succeeded", result, states, out, stages)
                except (OSError, ValueError, RuntimeError, ImportError) as exc:
                    result["worker_error"] = str(exc)
                    save_state(key, "failed", result, states, out, stages)
            for key, result in results.items():
                problem = result.get("error")
                if args.worker and result["worker_state"] == "failed":
                    problem = result.get("worker_error", "text worker failed")
                if args.worker and result["worker_state"] == "blocked":
                    details = result.get("cutout_handoff_errors", {})
                    problem = "worker blocked by " + ", ".join(
                        f"{dep} ({details[dep]})" if dep in details else dep for dep in result["blocked_by"])
                if problem:
                    print(f"{key}: {problem}", file=sys.stderr)
                    failed = True
            folder = out / f"stage_{n}"
            filename = f"summary.{args.bridge}.json" if args.bridge else "summary.json"
            try:
                folder.mkdir(parents=True, exist_ok=True)
                write_json(folder / filename, dict(stage=n, scope=SCOPE, verification="NOT_RUN",
                                                   text_worker_requested=bool(args.worker),
                                                   jobs=results, readback_counts=dict(totals)))
            except OSError as exc:
                print(f"Stage {n}: could not write summary: {exc}", file=sys.stderr)
                failed = True
            print(f"Stage {n}: {len(jobs)} job(s); " +
                  ", ".join(f"{k}={totals[k]}" for k in ("checked", "unavailable", "mismatch", "io_error")) +
                  (f", missing_cutout={totals['missing_cutout']}" if "cutout_endpoint_register" in plan else "") +
                  f"; job errors={sum('error' in entry for entry in results.values())}" +
                  (f"; worker outputs={sum(states[k]['worker_state'] == 'succeeded' for k in eligible)}"
                   f"; blocked={sum(states[k]['worker_state'] == 'blocked' for k in jobs)}"
                   if args.worker else ""))

    return 1 if failed else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, KeyError, TypeError) as exc:
        print(f"Preparation error: {exc}", file=sys.stderr)
        sys.exit(1)
