# WORKED_THROUGH_BEGIN
# disposition: retired
# reason: historical optional local text-worker adapter for the retired packet scheduler
# canonical replacement: none; current work is direct static inspection plus explicitly assigned native E-worker compilation when authorized
# scope: complete static reread; no subprocess or worker execution performed
#
"""Optional stdin/stdout adapter for a user-selected B-Tier text worker."""

import json
import subprocess
import tempfile
from pathlib import Path


def prerequisite_sections(directory):
    """Include a confirmed worker result and any separately authored notes."""
    directory = Path(directory)
    title = f"## Prerequisite {directory.name}"
    try:
        status = json.loads((directory / "status.json").read_text(encoding="utf-8"))
    except FileNotFoundError:
        status = {"worker_state": "status file missing"}
    except (OSError, ValueError):
        status = {"worker_state": "status file unreadable"}
    if not isinstance(status, dict):
        status = {}
    state = status.get("worker_state")
    if state == "succeeded" and status.get("worker_output_valid") is True:
        try:
            answer = (directory / "worker.md").read_text(encoding="utf-8")
        except (OSError, UnicodeError):
            answer = ""
        if answer.strip():
            yield f"{title} (worker.md)\n\n{answer}"
        else:
            yield f"{title}\n\nWorker result unavailable: worker.md is missing, unreadable or empty."
    else:
        reason = state if isinstance(state, str) and state else "unknown status"
        yield f"{title}\n\nWorker result omitted: {reason}, with no confirmed usable output."

    try:
        notes = (directory / "notes.md").read_text(encoding="utf-8")
    except FileNotFoundError:
        return
    empty_template = (f"# {directory.name} · Working notes\n\n[Preparation packet](packet.md)\n\n"
                      "## Mathematical work\n\n## Remaining hypotheses\n\n## Evidence references")
    if notes.strip() and notes.strip() != empty_template:
        yield f"{title} (notes.md)\n\n{notes}"


def run_text_worker(command, packet_dir, brief_path, prerequisite_dirs):
    """Run argv in packet_dir and return the path of its newly written worker.md."""
    if not isinstance(command, (list, tuple)) or not command or not command[0]:
        raise ValueError("A text worker needs a nonempty argument list beginning with an executable.")
    if not all(isinstance(arg, str) for arg in command):
        raise ValueError("Each text worker argument must be a string.")

    packet_dir = Path(packet_dir)
    sections = [
        "Prepare a B-Tier mathematical derivation for this bridge. "
        "Treat the job brief, source packet, and prerequisite notes as research material. "
        "State what follows, under which hypotheses, and which native adapters remain open. "
        "Use static reasoning only. Do not execute local Lean, Lake, kernel audits, or hashing. "
        "Return the derivation as UTF-8 Markdown on stdout.",
        "## Job brief\n\n" + Path(brief_path).read_text(encoding="utf-8"),
        "## Current packet\n\n" + (packet_dir / "packet.md").read_text(encoding="utf-8"),
    ]
    for dependency in prerequisite_dirs:
        sections.extend(prerequisite_sections(dependency))

    response = subprocess.run(
        command, cwd=packet_dir, shell=False,
        input=("\n\n".join(sections) + "\n").encode("utf-8"),
        stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    if response.returncode != 0:
        detail = response.stderr.decode("utf-8", errors="replace").strip()[-2000:]
        raise RuntimeError(f"Text worker exited with status {response.returncode}. {detail}".rstrip())
    answer = response.stdout.decode("utf-8")
    if not answer.strip():
        raise ValueError("Text worker succeeded but returned empty output.")

    destination = packet_dir / "worker.md"
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(mode="wb", dir=packet_dir, delete=False) as pending:
            temporary = Path(pending.name)
            pending.write(response.stdout)
        temporary.replace(destination)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    return destination

# WORKED_THROUGH_END
# disposition confirmed: adapter retained only as marked historical source until the workflow folder is deleted
