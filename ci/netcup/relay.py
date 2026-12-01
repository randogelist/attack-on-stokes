#!/usr/bin/env python3
"""Authenticated local transport. No Lean/Lake/Docker/sudo calls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import socket
import time

def connect(msg):
    s = socket.socket(socket.AF_UNIX)
    s.settimeout(120)
    s.connect("/run/ggh-warmbase/worker.sock")
    s.sendall(json.dumps(msg, separators=(",", ":")).encode() + b"\n")
    return s, s.makefile("rb")

def call(msg):
    s, f = connect(msg)
    with s, f:
        r = json.loads(f.readline(8 * 1024 * 1024))
        if "error" in r and "status" not in r:
            raise RuntimeError(r["error"])
        return r

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--health", action="store_true")
    p.add_argument("--mode", choices=["fast", "audit"], default="audit")
    a = p.parse_args()
    if a.health:
        r = call({"op": "health"})
        if r.get("status") != "READY_FOR_WORK_TEST":
            raise RuntimeError("BROKER_NOT_READY")
        print(json.dumps(r, indent=2))
        return
    if os.environ["GITHUB_REPOSITORY"] != "randogelist/attack-on-stokes" or not os.environ["GITHUB_REF"].startswith("refs/heads/"):
        raise RuntimeError("WRONG_REPOSITORY_OR_REF")
    req = {"id": os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"],
           "branch": os.environ["GITHUB_REF"].removeprefix("refs/heads/"),
           "commit": os.environ["GITHUB_SHA"], "mode": a.mode}
    out = Path("ci-results")
    out.mkdir(exist_ok=True)
    if call({"op": "submit", "request": req}).get("request") != req:
        raise RuntimeError("REQUEST_BINDING_MISMATCH")
    deadline = time.monotonic() + 3300
    while True:
        r = call({"op": "status", "id": req["id"]})
        if r.get("request") != req:
            raise RuntimeError("RECEIPT_BINDING_MISMATCH")
        if r["status"] not in ("QUEUED", "RUNNING"):
            break
        if time.monotonic() >= deadline:
            raise RuntimeError("OBSERVATION_DEADLINE; WORKER_STATE_RETAINED")
        time.sleep(3)
    (out / "receipt.json").write_text(json.dumps(r, indent=2) + "\n")
    print("GGH_WORK_TEST_STATUS=" + r["status"])
    if r["status"] == "NETCUP_WORK_PASS":
        s, f = connect({"op": "artifact", "id": req["id"]})
        with s, f:
            meta = json.loads(f.readline(8192))
            if meta != r["artifact"]:
                raise RuntimeError("ARTIFACT_RECEIPT_MISMATCH")
            h = hashlib.sha256()
            remaining = meta["size"]
            if not isinstance(remaining, int) or not 0 < remaining <= 512 * 1024 * 1024:
                raise RuntimeError("ARTIFACT_SIZE_REJECTED")
            tmp = out / "work-test.tar.partial"
            with tmp.open("xb") as dest:
                while remaining:
                    data = f.read(min(1024 * 1024, remaining))
                    if not data:
                        raise RuntimeError("TRUNCATED_ARTIFACT")
                    h.update(data)
                    dest.write(data)
                    remaining -= len(data)
            if h.hexdigest() != meta["sha256"]:
                raise RuntimeError("ARTIFACT_HASH_MISMATCH")
            tmp.rename(out / "work-test.tar")
        print("GGH_WORK_TEST_ARTIFACT_SHA256=" + meta["sha256"])
    elif r["status"] != "FAST_COMPILE_PASS":
        raise SystemExit(1)

if __name__ == "__main__":
    main()
