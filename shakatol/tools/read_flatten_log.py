"""Verify and extract a single SHAKATOL declaration graph from its native run."""
import argparse
import contextlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile


ROOT = "Shakatol.SHAKATOL"
READER = "/usr/local/lib/leaner-ci/native_diagnostics.py"
BASE = "/var/lib/leaner-ci-diagnostics"
KINDS = {"axiom", "definition", "theorem", "opaque", "quotient", "inductive",
         "constructor", "recursor"}
ANSI = re.compile(r"\x1b\[[0-?]*[ -/]*[@-~]")
STAMP = re.compile(r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z\s+")
MARK = re.compile(r"^(?:(?:info|warning):\s+[^\r\n]*?\.lean:\d+:\d+:\s*)?"
                  r"SHAKATOL_FLAT_(BEGIN|NODE|END|ERROR)\b\s*(.*)$")


def require(test, message):
    if not test:
        raise ValueError(message)


def exact_fields(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key: " + key)
        result[key] = value
    return result


def decode(text):
    return json.loads(text, object_pairs_hook=exact_fields)


def natural(value):
    return type(value) is int and value >= 0


def binding(args):
    require(re.fullmatch(r"[a-z0-9][a-z0-9_-]{0,95}", args.request), "invalid request ID")
    require(re.fullmatch(r"[a-f0-9]{40}", args.commit), "invalid full source revision")
    for number in (args.run, args.attempt):
        require(re.fullmatch(r"[1-9][0-9]{0,19}", number), "invalid run or attempt")
    return dict(request_id=args.request, source_repo="randogelist/attack-on-stokes",
                source_commit=args.commit, package_dir="shakatol",
                target="+Shakatol.Flatten:leanArts", slot="02", runner_name="Leaner-02",
                github_run_id=args.run, github_run_attempt=args.attempt)


def check_binding(record, expected):
    require(isinstance(record, dict) and all(record.get(k) == v for k, v in expected.items()),
            "native record does not match the requested source, target, worker, run, and attempt")


def check_terminal(record):
    require(type(record.get("exit_code")) is int and record["exit_code"] == 0
            and record.get("phase") in ("build", "restored"), "no successful terminal build")


def verify(rows, footer):
    require(rows and rows[0][1] == ROOT and rows[0][2] == "theorem", "incorrect root")
    require(isinstance(footer, dict), "invalid footer")
    count = len(rows)
    require(natural(footer.get("nodes")) and footer["nodes"] == count, "node count mismatch")
    names = {r[1] for r in rows}
    require(len(names) == count, "duplicate node name")
    edge_count = 0
    for row in rows:
        for refs in row[4:]:
            require(all(ref < count for ref in refs), "dangling dependency ID")
            edge_count += len(refs)
    require(natural(footer.get("edges")) and footer["edges"] == edge_count, "edge count mismatch")
    reached = {0}
    stack = [0]
    while stack:
        for refs in rows[stack.pop()][4:]:
            for dest in refs:
                if dest not in reached:
                    reached.add(dest)
                    stack.append(dest)
    require(len(reached) == count, "unreachable nodes")
    for field in ("axioms", "reportedAxioms"):
        vals = footer.get(field)
        require(isinstance(vals, list) and all(isinstance(v, str) and v for v in vals)
                and len(set(vals)) == len(vals), "invalid " + field)
    graph_axioms = {r[1] for r in rows if r[2] == "axiom"}
    require(set(footer["axioms"]) == graph_axioms, "graph axiom mismatch")
    # Structural edges can visit additional declarations beyond collectAxioms.
    require(set(footer["reportedAxioms"]) <= graph_axioms,
            "a Lean-reported axiom is absent from the graph")


def extract(stream, expected, job):
    rows = []
    header = footer = terminal = None
    for line in stream:
        line = STAMP.sub("", ANSI.sub("", line.rstrip("\r\n"))).strip()
        if job and line.startswith("LEANER_TEST "):
            event = decode(line[len("LEANER_TEST "):])
            check_binding(event, expected)
            if event.get("event") == "finished":
                require(terminal is None, "duplicate terminal event")
                check_terminal(event)
                require(footer is not None, "terminal event precedes the complete graph")
                terminal = event
            continue
        marker = MARK.fullmatch(line)
        if marker is None:
            continue
        require(terminal is None, "frame appears after terminal event")
        kind, payload = marker.groups()
        require(kind != "ERROR", "exporter reported failure: " + payload)
        value = decode(payload)
        if kind == "BEGIN":
            require(header is None and isinstance(value, dict) and value.get("root") == ROOT
                    and type(value.get("version")) is int and value["version"] == 1,
                    "invalid or repeated graph header")
            header = value
        else:
            require(header is not None and footer is None, "misordered graph frame")
            if kind == "END":
                footer = value
                continue
            require(isinstance(value, list) and len(value) == 7 and natural(value[0])
                    and value[0] == len(rows) and all(isinstance(s, str) and s for s in value[1:4])
                    and value[2] in KINDS, "invalid node or noncontiguous ID")
            for refs in value[4:]:
                require(isinstance(refs, list) and all(natural(v) for v in refs)
                        and len(set(refs)) == len(refs), "invalid node references")
            rows.append(value)
    require(footer is not None, "complete graph footer missing")
    require(not job or terminal is not None, "matching terminal event missing")
    verify(rows, footer)
    return dict(format="shakatol-flat-v1", binding=expected, header=header,
                columns=["id", "name", "kind", "module", "type", "value", "structural"],
                nodes=rows, footer=footer)


@contextlib.contextmanager
def native_log(expected):
    response = subprocess.run([sys.executable, "-I", "-B", READER, "logs", "--slot", "02",
                               "--request", expected["request_id"], "--run", expected["github_run_id"],
                               "--attempt", expected["github_run_attempt"]], check=True,
                              capture_output=True, timeout=30)
    status = decode(response.stdout)
    check_binding(status.get("record"), expected)
    require(status.get("state") == "FINISHED", "native run is not finished")
    check_terminal(status)
    meta = status["compiler_log"]
    start, size, tail = meta["offset"], meta["size_at_read"], meta["tail"]
    require(natural(start) and natural(size) and start <= size and isinstance(tail, str),
            "invalid native compiler log metadata")
    directories = (BASE, "slot-02", expected["request_id"],
                   expected["github_run_id"] + "-" + expected["github_run_attempt"])
    flags = os.O_DIRECTORY | os.O_NOFOLLOW | os.O_RDONLY
    with contextlib.ExitStack() as cleanup:
        directory = None
        for component in directories:
            directory = os.open(component, flags, dir_fd=directory)
            cleanup.callback(os.close, directory)
        fd = os.open("compiler.log", os.O_NOFOLLOW | os.O_NONBLOCK | os.O_RDONLY, dir_fd=directory)
        cleanup.callback(os.close, fd)
        info = os.fstat(fd)
        require(stat.S_ISREG(info.st_mode) and info.st_nlink == 1 and
                info.st_uid == os.fstat(directory).st_uid and info.st_size == size,
                "compiler log identity or size mismatch")
        require(os.pread(fd, size - start, start).decode("utf-8", "replace") == tail,
                "compiler log no longer matches authenticated reader")
        with os.fdopen(os.dup(fd), encoding="utf-8", errors="strict") as source:
            yield source


def output(graph, destination):
    if destination is None:
        json.dump(graph, sys.stdout, ensure_ascii=False, separators=(",", ":"))
        print()
        return
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=destination.parent,
                                         delete=False) as handle:
            temporary = Path(handle.name)
            json.dump(graph, handle, ensure_ascii=False, separators=(",", ":"))
            handle.write("\n")
        os.replace(temporary, destination)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    print(f'SHAKATOL_TREE_READY | {len(graph["nodes"])} nodes | {graph["footer"]["edges"]} edges | {destination}',
          file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", required=True)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--run", required=True)
    parser.add_argument("--attempt", required=True)
    parser.add_argument("--job-log", type=Path, help="completed ordinary Worker 2 GitHub job log")
    parser.add_argument("--out", type=Path, help="write JSON here, otherwise emit JSON on stdout")
    args = parser.parse_args()
    expected = binding(args)
    reader = args.job_log.open(encoding="utf-8-sig") if args.job_log else native_log(expected)
    with reader as stream:
        graph = extract(stream, expected, args.job_log is not None)
    output(graph, args.out)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, TypeError, KeyError, subprocess.SubprocessError) as error:
        print(f"SAFE_STOP: {error}", file=sys.stderr)
        sys.exit(1)
