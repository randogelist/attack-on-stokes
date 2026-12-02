#!/usr/bin/env python3
"""Isolated GGH work-test broker. No production admission or proof promotion."""
import argparse
import concurrent.futures
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import pwd
import re
import shutil
import socket
import socketserver
import stat
import struct
import subprocess
import tarfile
import tempfile
import threading
import time

ROOT = Path("/var/lib/ggh-warmbase")
CONF = Path("/etc/ggh-warmbase")
SOCK = Path("/run/ggh-warmbase/worker.sock")
DOCKER = ["/usr/bin/docker", "--host", "unix:///var/run/docker.sock"]
REPO = "https://github.com/randogelist/attack-on-stokes.git"
POLICY = {}
POOL = None
REQUEST_LOCK = threading.Lock()
HEX = re.compile(r"[0-9a-f]{40}")
BRANCH = re.compile(r"(?:main|bridge/B[0-9]{2}(?:-[a-z0-9-]{1,40})?)")
RID = re.compile(r"[0-9]{1,20}-[0-9]{1,6}")
MODULE = re.compile(r"(?:GGH|Spine(?:\.[A-Za-z][A-Za-z0-9_]*)+)")
NAME = re.compile(r"AttackOnStokes\.[A-Za-z][A-Za-z0-9_]*")
EXT = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")

def require(test, message):
    if not test:
        raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def canonical(obj):
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()

def read_json(p):
    return json.loads(p.read_text(encoding="utf-8"))

def atomic(p, obj):
    p.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=p.parent, delete=False) as f:
        f.write(canonical(obj) + b"\n")
        f.flush()
        os.fsync(f.fileno())
        tmp = Path(f.name)
    os.replace(tmp, p)
    fd = os.open(p.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)

def cmd(argv, timeout=120, cwd=None, check=True):
    env = {"PATH": "/usr/bin:/bin", "HOME": str(ROOT), "LANG": "C.UTF-8",
           "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null",
           "GIT_TERMINAL_PROMPT": "0", "GIT_CONFIG_COUNT": "1",
           "GIT_CONFIG_KEY_0": "core.hooksPath", "GIT_CONFIG_VALUE_0": "/dev/null"}
    return subprocess.run(argv, cwd=cwd, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, timeout=timeout, check=check)

def docker(*args, **kw):
    return cmd(DOCKER + list(args), **kw)

def git(*args, **kw):
    return cmd(["/usr/bin/git", "--git-dir", str(ROOT / "repo.git"), *args], **kw)

def safe_root_file(p):
    st = p.lstat()
    require(stat.S_ISREG(st.st_mode) and st.st_uid == 0 and not st.st_mode & 0o022,
            "UNTRUSTED_ROOT_POLICY_FILE")

def initialize():
    global POLICY
    require(os.geteuid() == 0, "NETCUP_ROOT_MANAGED_SERVICE_REQUIRED")
    safe_root_file(CONF / "policy.json")
    POLICY = read_json(CONF / "policy.json")
    require(socket.gethostname().split(".")[0] == POLICY["host"] ==
            "v2202607376101477840", "WRONG_HOST")
    require(POLICY["repository"] == "randogelist/attack-on-stokes" and
            POLICY["classification"] == "WORK_TEST_ONLY" and
            POLICY["parallel_compiles"] == 1, "POLICY_SCOPE_MISMATCH")
    require(all(MODULE.fullmatch(m) for m in POLICY["modules"]) and
            len(set(POLICY["modules"])) == len(POLICY["modules"]) and
            all(NAME.fullmatch(e["name"]) and e["module"] in POLICY["modules"]
                for e in POLICY["endpoints"]), "INVALID_ENDPOINT_POLICY")
    require(set(POLICY["imports"]) == set(POLICY["modules"]), "IMPORT_POLICY_MISSING")
    require(all(re.fullmatch(r"Mathlib(?:\.[A-Za-z][A-Za-z0-9_]*)+", d)
                for d in POLICY["external_imports"]), "EXTERNAL_IMPORT_POLICY_INVALID")
    seen = set()
    for module in POLICY["modules"]:
        require(all(dep in POLICY["external_imports"] or dep in seen for dep in POLICY["imports"][module]),
                "IMPORT_GRAPH_NOT_TOPOLOGICAL")
        seen.add(module)
    ROOT.mkdir(mode=0o700, exist_ok=True)
    for d in ("requests", "branches"):
        (ROOT / d).mkdir(mode=0o700, exist_ok=True)
    if not (ROOT / "repo.git").exists():
        cmd(["/usr/bin/git", "init", "--bare", str(ROOT / "repo.git")])
    require(docker("image", "inspect", "--format", "{{.Id}}",
                   POLICY["foundation_image"]).stdout.decode().strip() ==
            POLICY["foundation_image"], "PINNED_FOUNDATION_IMAGE_ABSENT")

def mem_available_kib():
    for line in Path("/proc/meminfo").read_text().splitlines():
        if line.startswith("MemAvailable:"):
            return int(line.split()[1])
    return 0

def branch_path(branch):
    require(BRANCH.fullmatch(branch), "BRANCH_NOT_ALLOWED")
    return ROOT / "branches" / branch.replace("/", "--")

def inspect_container(name):
    p = docker("container", "inspect", name, check=False)
    if p.returncode:
        require(p.returncode == 1 and (b"No such" in p.stderr or b"no such" in p.stderr),
                "DOCKER_INSPECT_FAILED")
        return None
    return json.loads(p.stdout)[0]

def owned_container(branch, state, create=True):
    name = "ggh-warm-" + branch.replace("/", "--")
    marker = state / "container.json"
    existing = inspect_container(name)
    reused = existing is not None
    if existing is None:
        require(create and not marker.exists(), "REGISTERED_CONTAINER_LOST")
        out = state / "out"
        out.mkdir(mode=0o700, exist_ok=True)
        os.chown(out, 10000, 10000)
        os.chmod(out, 0o700)
        ident = docker("create", "--name", name,
            "--label", "io.ggh.owner=attack-on-stokes",
            "--label", "io.ggh.branch=" + branch,
            "--label", "io.ggh.classification=work-test",
            "--network", "none", "--read-only", "--init",
            "--user", "10000:10000", "--cap-drop", "ALL",
            "--security-opt", "no-new-privileges",
            "--pids-limit", "128", "--memory", str(POLICY["memory_gib"]) + "g",
            "--memory-swap", str(POLICY["memory_gib"]) + "g",
            "--cpus", str(POLICY["cpus"]),
            "--tmpfs", "/tmp:rw,nosuid,nodev,size=512m",
            "--mount", "type=bind,src=" + str(state / "src") + ",dst=/src,readonly",
            "--mount", "type=bind,src=" + str(out) + ",dst=/out",
            "--entrypoint", "/bin/sleep", POLICY["foundation_image"], "infinity").stdout.decode().strip()
        atomic(marker, {"id": ident, "name": name, "branch": branch,
                        "image": POLICY["foundation_image"]})
        existing = inspect_container(name)
    require(marker.exists(), "UNREGISTERED_CONTAINER_NAME_COLLISION")
    mark = read_json(marker)
    labels = existing["Config"]["Labels"]
    require(existing["Id"] == mark["id"] and existing["Image"] == POLICY["foundation_image"]
            and mark["branch"] == branch and labels["io.ggh.owner"] == "attack-on-stokes"
            and labels["io.ggh.branch"] == branch, "CONTAINER_IDENTITY_MISMATCH")
    host = existing["HostConfig"]
    mounts = {m["Destination"]: m for m in existing["Mounts"]}
    require(host["NetworkMode"] == "none" and host["ReadonlyRootfs"]
            and not host["Privileged"] and existing["Config"]["User"] == "10000:10000"
            and "ALL" in (host["CapDrop"] or [])
            and any("no-new-privileges" in s for s in (host["SecurityOpt"] or [])),
            "CONTAINER_POLICY_MISMATCH")
    require(set(mounts) in ({"/src", "/out"}, {"/src", "/out", "/tmp"})
            and mounts["/src"]["Source"] == str(state / "src") and not mounts["/src"]["RW"]
            and mounts["/out"]["Source"] == str(state / "out") and mounts["/out"]["RW"],
            "CONTAINER_MOUNT_MISMATCH")
    return existing["Id"], reused

# Fixed shell; no submitted command strings. Captured environment in the
# immutable accelerated foundation image. /out is the owned module overlay.
DIRECT = r'''
for n in LEAN_PATH LEAN_SRC_PATH LD_LIBRARY_PATH LEAN_SYSROOT PATH; do
  test -r "/opt/spinal-mathlib-env/$n"
done
IFS= read -r LEAN_PATH < /opt/spinal-mathlib-env/LEAN_PATH
IFS= read -r LEAN_SRC_PATH < /opt/spinal-mathlib-env/LEAN_SRC_PATH
IFS= read -r LD_LIBRARY_PATH < /opt/spinal-mathlib-env/LD_LIBRARY_PATH
IFS= read -r LEAN_SYSROOT < /opt/spinal-mathlib-env/LEAN_SYSROOT
IFS= read -r PATH < /opt/spinal-mathlib-env/PATH
LEAN_PATH="/out:$LEAN_PATH"
export LEAN_PATH LEAN_SRC_PATH LD_LIBRARY_PATH PATH
if [ -n "$LEAN_SYSROOT" ]; then export LEAN_SYSROOT; else unset LEAN_SYSROOT; fi
export HOME=/tmp
exec /opt/lean/bin/lean "$@"
'''
def dexec(cid, args, timeout=600, check=True):
    return docker("exec", "--workdir", "/src", cid, "/bin/sh", "-ec",
                  DIRECT, "ggh-direct-lean", *args, timeout=timeout, check=check)

def regular_bytes(root, relative, limit=128 * 1024 * 1024):
    p = root
    require(not p.is_symlink(), "ARTIFACT_ROOT_SYMLINK")
    for part in Path(relative).parts:
        require(part not in ("", ".", "..", "/"), "UNSAFE_ARTIFACT_PATH")
        p = p / part
        require(not p.is_symlink(), "ARTIFACT_SYMLINK")
    st = p.stat()
    require(stat.S_ISREG(st.st_mode) and st.st_nlink == 1 and st.st_size <= limit,
            "ARTIFACT_NOT_REGULAR_OR_TOO_LARGE")
    with p.open("rb") as f:
        return f.read(limit + 1)

def check_output_tree(state):
    out = state / "out"
    allowed = {m.replace(".", "/") + s for m in POLICY["modules"] for s in EXT}
    directories = {str(p) for rel in allowed for p in Path(rel).parents if str(p) != "."}
    for path in out.rglob("*"):
        rel = path.relative_to(out).as_posix()
        st = path.lstat()
        require(not stat.S_ISLNK(st.st_mode), "OUTPUT_SYMLINK")
        if stat.S_ISDIR(st.st_mode):
            require(rel in directories, "UNEXPECTED_OUTPUT_DIRECTORY")
        else:
            require(rel in allowed and stat.S_ISREG(st.st_mode) and st.st_nlink == 1,
                    "UNEXPECTED_OUTPUT_FILE")

def output_inventory(state, module):
    out = state / "out"
    stem = module.replace(".", "/")
    result = {}
    for suffix in EXT:
        rel = stem + suffix
        p = out / rel
        if p.exists() or p.is_symlink():
            data = regular_bytes(out, rel)
            result[rel] = {"size": len(data), "sha256": sha(data)}
    require(stem + ".olean" in result and result[stem + ".olean"]["size"] > 0,
            "MISSING_MODULE_BINARY")
    return result

def audit_source():
    names = ", ".join(chr(96) + e["name"] for e in POLICY["endpoints"])
    allowed = ", ".join(chr(96) + n for n in ("propext", "Classical.choice", "Quot.sound"))
    return ("import Spine.Main\nimport Lean\nopen Lean Elab Command\n"
            "run_cmd do\n"
            "  let targets : Array Name := #[" + names + "]\n"
            "  let allowed : Array Name := #[" + allowed + "]\n"
            "  for target in targets do\n"
            "    let env ← getEnv\n"
            "    let some info := env.find? target | throwError \"GGH_TARGET_MISSING\"\n"
            "    let ok := match info with\n"
            "      | .thmInfo _ => true\n"
            "      | _ => match getOriginalConstKind? env target with\n"
            "        | some .thm => true\n"
            "        | _ => false\n"
            "    unless ok do throwError \"GGH_NOT_THEOREM\"\n"
            "    let axioms ← collectAxioms target\n"
            "    unless axioms.all (fun a => allowed.contains a) do\n"
            "      throwError \"GGH_UNAPPROVED_AXIOMS {target} {axioms}\"\n"
            "    logInfo m!\"GGH_AUDIT {target}: {axioms}; type={reprStr info.type}\"\n"
            "  logInfo m!\"GGH_AUDIT_COMPLETE={targets.size}\"\n").encode()

def file_digest(p):
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()

def package(run, state, records, sources, audit_log):
    bundle = run / "work-test.tar"
    with tarfile.open(bundle, "x") as tar:
        def add_bytes(name, data):
            info = tarfile.TarInfo(name)
            info.size = len(data)
            info.mode = 0o444
            tar.addfile(info, io.BytesIO(data))
        for rel, data in sources.items():
            add_bytes("source/" + rel, data)
        add_bytes("policy.json", canonical(POLICY))
        add_bytes("request.json", (run / "request.json").read_bytes())
        add_bytes("audit/Audit.lean", audit_source())
        add_bytes("audit/audit.log", audit_log)
        add_bytes("inventory.json", canonical(records))
        for rec in records.values():
            for rel, meta in rec["outputs"].items():
                data = regular_bytes(state / "out", rel)
                require(len(data) == meta["size"] and sha(data) == meta["sha256"],
                        "BINARY_READBACK_MISMATCH")
                add_bytes("binary/" + rel, data)
    with bundle.open("rb") as f:
        os.fsync(f.fileno())
    require(bundle.stat().st_size <= 512 * 1024 * 1024, "WORK_TEST_ARCHIVE_TOO_LARGE")
    return {"size": bundle.stat().st_size, "sha256": file_digest(bundle)}

def write_source(path, data, root):
    path.parent.mkdir(parents=True, exist_ok=True)
    p = path.parent
    while p != root:
        p.chmod(0o755)
        p = p.parent
    path.write_bytes(data)
    path.chmod(0o644)

def build(req):
    run = ROOT / "requests" / req["id"]
    result = {"request": req, "status": "RUNNING", "classification": "WORK_TEST_ONLY",
              "provider_pin_adopted": False, "final_certificate": False,
              "root_GGH_proved": False, "production_admission": False,
              "stages": [], "started": time.time()}
    atomic(run / "result.json", result)
    state = branch_path(req["branch"])
    cid = None
    cache_dirty = False
    start = time.monotonic()
    with (ROOT / "worker.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        try:
            require(not (state / "closed.json").exists(), "BRANCH_RETIRED")
            require(mem_available_kib() >= (POLICY["memory_gib"] + 1) * 1024 * 1024,
                    "INSUFFICIENT_AVAILABLE_MEMORY")
            state.mkdir(mode=0o700, exist_ok=True)
            src = state / "src"
            src.mkdir(mode=0o755, exist_ok=True)
            src.chmod(0o755)
            git("fetch", "--no-tags", REPO, "refs/heads/" + req["branch"], timeout=180)
            tip = git("rev-parse", "FETCH_HEAD").stdout.decode().strip()
            require(tip == req["commit"], "STALE_OR_MISMATCHED_BRANCH_HEAD")
            require(git("show", tip + ":lean-toolchain").stdout.decode().strip() ==
                    POLICY["toolchain"], "SOURCE_TOOLCHAIN_PIN_CHANGED")
            endpoint_bytes = git("show", tip + ":Spine/ENDPOINTS.json").stdout
            endpoint_manifest = json.loads(endpoint_bytes)
            require(endpoint_manifest["modules"] == POLICY["modules"] and
                    [{k: e[k] for k in ("index", "name", "module")} for e in endpoint_manifest["endpoints"]]
                    == POLICY["endpoints"], "ENDPOINT_POLICY_UPDATE_REQUIRED")
            sources = {"lean-toolchain": git("show", tip + ":lean-toolchain").stdout,
                       "Spine/ENDPOINTS.json": endpoint_bytes}
            for module in POLICY["modules"]:
                rel = module.replace(".", "/") + ".lean"
                item = git("ls-tree", tip, "--", rel).stdout.decode().strip()
                require(item.startswith(("100644 blob ", "100755 blob ")), "NONREGULAR_SOURCE")
                data = git("show", tip + ":" + rel).stdout
                require(len(data) <= 2 * 1024 * 1024, "SOURCE_TOO_LARGE")
                # This is a conservative reviewed-header check, not a Lean parser.
                # Any changed import header requires an explicit policy update.
                imports = []
                for line in data.decode("utf-8").splitlines():
                    m = re.fullmatch(r"\s*(?:public\s+)?import\s+([A-Za-z][A-Za-z0-9_.]*)\s*", line)
                    if m:
                        imports.append(m.group(1))
                require(imports == POLICY["imports"][module], "IMPORT_POLICY_UPDATE_REQUIRED:" + module)
                sources[rel] = data
            cid, reused = owned_container(req["branch"], state)
            result.update(container_id=cid, container_reused=reused,
                          source_commit=tip, foundation_image=POLICY["foundation_image"],
                          toolchain=POLICY["toolchain"], mathlib_commit=POLICY["mathlib_commit"])
            if inspect_container(cid)["State"]["Running"]:
                docker("stop", "-t", "5", cid)
            for rel, data in sources.items():
                write_source(src / rel, data, src)
                saved = run / "source" / rel
                saved.parent.mkdir(parents=True, exist_ok=True)
                saved.write_bytes(data)
            write_source(src / "Audit.lean", audit_source(), src)
            check_output_tree(state)
            cache = read_json(state / "cache.json") if (state / "cache.json").exists() else {}
            old = cache.get("modules", {}) if cache.get("image") == POLICY["foundation_image"] else {}
            skip = set()
            prefix_clean = True
            records = {}
            for module in POLICY["modules"]:
                rel = module.replace(".", "/") + ".lean"
                if prefix_clean:
                    try:
                        previous = old[module]
                        require(previous["source_sha256"] == sha(sources[rel])
                                and previous["outputs"] == output_inventory(state, module),
                                "CACHE_STALE")
                        records[module] = previous
                        skip.add(module)
                    except (KeyError, OSError, RuntimeError):
                        prefix_clean = False
            (state / "cache.json").unlink(missing_ok=True)
            cache_dirty = True
            docker("start", cid)
            # Clear every invalidated owned binary before any source compile.
            # This avoids accidental imports of stale downstream modules.
            invalid = ["/out/" + m.replace(".", "/") + s
                       for m in POLICY["modules"] if m not in skip for s in EXT]
            if invalid:
                docker("exec", cid, "/bin/rm", "-f", *invalid)
            docker("exec", cid, "/usr/bin/test", "-r", "/opt/mathlib/.lake/build/lib/lean/Mathlib.olean")
            version = dexec(cid, ["--version"]).stdout.decode().strip()
            require("version 4.33.0" in version, "LEAN_VERSION_MISMATCH")
            result["lean_version"] = version
            for module in POLICY["modules"]:
                if module in skip:
                    result["stages"].append({"module": module, "status": "REUSED", "seconds": 0})
                    continue
                stem = module.replace(".", "/")
                # Only approved module names become output paths.
                docker("exec", cid, "/bin/mkdir", "-p", "/out/" + str(Path(stem).parent))
                docker("exec", cid, "/bin/rm", "-f", *["/out/" + stem + s for s in EXT])
                started = time.monotonic()
                p = dexec(cid, ["-M", str(POLICY["lean_heap_mib"]), "-R", "/src",
                    "-o", "/out/" + stem + ".olean", "-i", "/out/" + stem + ".ilean",
                    "/src/" + stem + ".lean"], timeout=600, check=False)
                log = p.stdout + b"\n" + p.stderr
                (run / (module + ".log")).write_bytes(log)
                result["stages"].append({"module": module, "status": "PASS" if p.returncode == 0 else "FAIL",
                    "seconds": round(time.monotonic() - started, 3), "exit_code": p.returncode,
                    "last_lines": log.decode(errors="replace").splitlines()[-15:]})
                require(p.returncode == 0, "LEAN_MODULE_FAILED:" + module)
            audit_log = b""
            if req["mode"] == "audit":
                p = dexec(cid, ["-M", str(POLICY["lean_heap_mib"]), "-R", "/src", "/src/Audit.lean"],
                          timeout=600, check=False)
                audit_log = p.stdout + b"\n" + p.stderr
                (run / "audit.log").write_bytes(audit_log)
                result["audit_tail"] = audit_log.decode(errors="replace").splitlines()[-15:]
                require(p.returncode == 0 and
                        ("GGH_AUDIT_COMPLETE=" + str(len(POLICY["endpoints"]))).encode() in audit_log,
                        "THEOREM_AUDIT_FAILED")
            docker("stop", "-t", "5", cid)
            check_output_tree(state)
            for module in POLICY["modules"]:
                rel = module.replace(".", "/") + ".lean"
                records[module] = {"source_sha256": sha(sources[rel]),
                                   "outputs": output_inventory(state, module)}
                if module in skip:
                    require(records[module] == old[module], "REUSED_OUTPUT_CHANGED")
            atomic(state / "cache.json", {"image": POLICY["foundation_image"], "commit": tip,
                                          "modules": records})
            cache_dirty = False
            result["reused_modules"] = len(skip)
            result["rebuilt_modules"] = len(POLICY["modules"]) - len(skip)
            if req["mode"] == "audit":
                result["artifact"] = package(run, state, records, sources, audit_log)
                result["audit_count"] = len(POLICY["endpoints"])
                result["status"] = "NETCUP_WORK_PASS"
                atomic(state / "last-audit.json", {"request_id": req["id"], "commit": tip,
                    "container_id": cid, "artifact": result["artifact"], "status": result["status"]})
            else:
                result["status"] = "FAST_COMPILE_PASS"
        except Exception as e:
            result["status"] = "BLOCKED_OR_FAIL"
            result["error"] = str(e)[:800]
        finally:
            if cid:
                try:
                    if inspect_container(cid)["State"]["Running"]:
                        docker("stop", "-t", "5", cid)
                    result["container_retained"] = True
                except Exception:
                    result["status"] = "BLOCKED_OR_FAIL"
                    result["error"] = "CONTAINER_STOP_NOT_CONFIRMED"
            if cache_dirty:
                (state / "cache.json").unlink(missing_ok=True)
            result["elapsed_seconds"] = round(time.monotonic() - start, 3)
            atomic(run / "result.json", result)

def validate(req):
    require(set(req) == {"id", "branch", "commit", "mode"}, "INVALID_REQUEST_FIELDS")
    require(isinstance(req["id"], str) and RID.fullmatch(req["id"])
            and isinstance(req["branch"], str) and BRANCH.fullmatch(req["branch"])
            and isinstance(req["commit"], str) and HEX.fullmatch(req["commit"])
            and req["mode"] in ("fast", "audit"), "INVALID_REQUEST")

class Handler(socketserver.StreamRequestHandler):
    def handle(self):
        try:
            _, uid, _ = struct.unpack("3i", self.connection.getsockopt(socket.SOL_SOCKET,
                                       socket.SO_PEERCRED, struct.calcsize("3i")))
            require(uid in (0, pwd.getpwnam("ggh-relay").pw_uid), "PEER_NOT_AUTHORIZED")
            self.connection.settimeout(120)
            raw = self.rfile.readline(8193)
            require(len(raw) <= 8192, "REQUEST_TOO_LARGE")
            msg = json.loads(raw)
            op = msg.get("op")
            if op == "health":
                self.reply({"status": "READY_FOR_WORK_TEST", "foundation_image": POLICY["foundation_image"],
                            "available_kib": mem_available_kib(), "production": False})
            elif op == "submit":
                req = msg["request"]
                validate(req)
                p = ROOT / "requests" / req["id"]
                with REQUEST_LOCK:
                    if p.exists():
                        require(read_json(p / "request.json") == req, "REQUEST_ID_COLLISION")
                    else:
                        pending = sum(read_json(x).get("status") in ("QUEUED", "RUNNING")
                                      for x in (ROOT / "requests").glob("*/result.json"))
                        require(pending < 8, "WORK_TEST_QUEUE_FULL")
                        require(not (branch_path(req["branch"]) / "closed.json").exists(), "BRANCH_RETIRED")
                        p.mkdir(mode=0o700)
                        atomic(p / "request.json", req)
                        atomic(p / "result.json", {"request": req, "status": "QUEUED"})
                        POOL.submit(build, req)
                self.reply({"status": "ACCEPTED", "request": req})
            elif op in ("status", "artifact"):
                rid = msg.get("id")
                require(isinstance(rid, str) and RID.fullmatch(rid), "BAD_REQUEST_ID")
                p = ROOT / "requests" / rid
                result = read_json(p / "result.json")
                if op == "status":
                    self.reply(result)
                else:
                    require(result["status"] == "NETCUP_WORK_PASS", "NO_PASS_ARTIFACT")
                    artifact = p / "work-test.tar"
                    meta = result["artifact"]
                    require(artifact.stat().st_size == meta["size"] and file_digest(artifact) ==
                            meta["sha256"], "ARTIFACT_READBACK_FAILED")
                    self.reply(meta)
                    with artifact.open("rb") as f:
                        shutil.copyfileobj(f, self.wfile)
            else:
                raise RuntimeError("OPERATION_NOT_ALLOWED")
        except Exception as e:
            try:
                self.reply({"error": str(e)[:500]})
            except OSError:
                pass

    def reply(self, obj):
        self.wfile.write(canonical(obj) + b"\n")
        self.wfile.flush()

class Server(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True

def serve():
    global POOL
    initialize()
    # Interrupted work is never replayed or counted as a pass.
    for p in (ROOT / "requests").iterdir():
        q = p / "result.json"
        if q.is_file():
            r = read_json(q)
            if r.get("status") in ("QUEUED", "RUNNING"):
                r["status"] = "UNKNOWN_AFTER_RESTART"
                atomic(q, r)
    POOL = concurrent.futures.ThreadPoolExecutor(max_workers=1)
    if SOCK.exists():
        require(stat.S_ISSOCK(SOCK.lstat().st_mode), "SOCKET_PATH_COLLISION")
        SOCK.unlink()
    with Server(str(SOCK), Handler) as server:
        os.chown(SOCK, 0, pwd.getpwnam("ggh-relay").pw_gid)
        SOCK.chmod(0o660)
        server.serve_forever()

def retire(branch, commit):
    initialize()
    require(branch != "main" and BRANCH.fullmatch(branch) and HEX.fullmatch(commit),
            "ONLY_EXACT_BRIDGE_BRANCH_RETIREMENT")
    state = branch_path(branch)
    verifier = CONF / "verify-terminal"
    require(verifier.exists(), "PRODUCTION_TERMINAL_VERIFIER_NOT_CONFIGURED")
    safe_root_file(verifier)
    with (ROOT / "worker.lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        remote = git("ls-remote", "--heads", REPO, "refs/heads/" + branch).stdout.decode().strip()
        require(remote == commit + "\trefs/heads/" + branch, "BRANCH_HEAD_CHANGED")
        marker = read_json(state / "container.json")
        cid = marker["id"]
        last = read_json(state / "last-audit.json")
        require(last["commit"] == commit and last["container_id"] == cid and
                last["status"] == "NETCUP_WORK_PASS", "LAST_WORK_AUDIT_MISMATCH")
        r = read_json(ROOT / "requests" / last["request_id"] / "result.json")
        require(r["status"] == "NETCUP_WORK_PASS" and r["artifact"] == last["artifact"],
                "LAST_AUDIT_RECEIPT_MISMATCH")
        a = ROOT / "requests" / last["request_id"] / "work-test.tar"
        require(a.stat().st_size == last["artifact"]["size"] and
                file_digest(a) == last["artifact"]["sha256"], "RETAINED_WORK_ARTIFACT_MISMATCH")
        # External trusted verifier adapter is intentionally not fabricated.
        # The provider has not implemented production terminal verification.
        v = json.loads(cmd([str(verifier), POLICY["repository"], branch, commit, cid],
                           timeout=120).stdout)
        require(v.get("repository") == POLICY["repository"] and v.get("branch") == branch
                and v.get("source_commit") == commit and v.get("container_id") == cid
                and v.get("terminal_signal") in ("SUCCESS_SNAP", "SOFT_SNAP")
                and isinstance(v.get("exact_theorem"), str) and v["exact_theorem"]
                and all(v.get(k) is True for k in ("receipt_signature_verified",
                    "final_certificate_verified", "database_admission_verified",
                    "publication_readback_verified", "binary_readback_verified",
                    "lease_released_verified", "exact_target_binding_verified",
                    "certified_archive_retained_verified")), "TERMINAL_CLOSURE_NOT_VERIFIED")
        observed = inspect_container(cid)
        if observed is not None:
            checked, _ = owned_container(branch, state, create=False)
            require(checked == cid and not observed["State"]["Running"],
                    "CONTAINER_NOT_IDLE_OR_MISMATCHED")
        elif not (state / "closed.json").exists():
            raise RuntimeError("CONTAINER_LOST_BEFORE_RETIREMENT")
        atomic(state / "closed.json", {"status": "RELEASE_APPROVED", "evidence": v,
                                       "container_id": cid, "commit": commit})
        if observed is not None:
            docker("rm", cid)  # No -f, no -v, no prune.
        require(inspect_container(cid) is None, "CONTAINER_REMOVAL_NOT_CONFIRMED")
        atomic(state / "closed.json", {"status": "CONTAINER_REMOVED", "evidence": v,
                                       "container_id": cid, "commit": commit})
        print("GGH_BRANCH_CONTAINER_REMOVED=" + cid)

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("command", choices=["serve", "retire"])
    p.add_argument("branch", nargs="?")
    p.add_argument("commit", nargs="?")
    a = p.parse_args()
    if a.command == "serve":
        serve()
    else:
        require(a.branch is not None and a.commit is not None, "BRANCH_AND_COMMIT_REQUIRED")
        retire(a.branch, a.commit)
