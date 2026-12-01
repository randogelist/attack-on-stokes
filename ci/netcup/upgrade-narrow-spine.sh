#!/usr/bin/env bash
# Reviewed Netcup-only policy/source upgrade; no Lean execution.
# Keeps all retained workspaces, receipts, Docker containers and shared cache.
set -euo pipefail
test "$(id -u)" = 0
test "$(hostname -s)" = v2202607376101477840
dir="$(cd -- "$(dirname -- "$0")" && pwd -P)"
repo="$(git -C "$dir" rev-parse --show-toplevel)"
old=7b6858b56d4ea66ae9b49a531b60f87b43efb697
test "$(git -C "$repo" remote get-url origin)" = https://github.com/randogelist/attack-on-stokes.git
git -C "$repo" diff --quiet HEAD -- ci/netcup
systemctl is-active --quiet ggh-warmbase.service
systemctl is-active --quiet ggh-actions-relay.service
python3 -I -B - "$dir" <<'PY'
import ast,json,pathlib,sys
d=pathlib.Path(sys.argv[1])
for name in ("worker.py","relay.py"):
    ast.parse((d/name).read_text(),filename=name)
p=json.loads((d/"policy.json").read_text())
assert p["classification"]=="WORK_TEST_ONLY"
assert p["memory_gib"]==6 and p["lean_heap_mib"]==4096
assert len(p["modules"])==13 and len(p["endpoints"])==31
assert "Mathlib" not in p["external_imports"]
print("GGH_NARROW_POLICY_STATIC_PASS")
PY
exec 9>/var/lib/ggh-warmbase/worker.lock
flock -n 9 || { echo GGH_WORKER_BUSY_RETRY_AFTER_RUN; exit 1; }
python3 -I -B - <<'PY'
import json,pathlib
for p in pathlib.Path("/var/lib/ggh-warmbase/requests").glob("*/result.json"):
    r=json.loads(p.read_text())
    if r.get("status") in ("QUEUED","RUNNING"):
        raise SystemExit("GGH_WORKER_HAS_PENDING_REQUEST")
PY
# Verify exact installed bytes from the prior reviewed installation.
for name in worker.py relay.py policy.json; do
  dst=/opt/ggh-warmbase/$name
  if test "$name" = policy.json; then dst=/etc/ggh-warmbase/$name; fi
  test -f "$dst" && test ! -L "$dst"
  if ! git -C "$repo" show "$old:ci/netcup/$name" | cmp -s - "$dst"; then
    echo "GGH_PREVIOUS_INSTALL_MISMATCH:$name" >&2
    exit 1
  fi
done
backup="$(mktemp -d /var/lib/ggh-warmbase/policy-backup.XXXXXXXX)"
chmod 0700 "$backup"
cp -p /opt/ggh-warmbase/worker.py /opt/ggh-warmbase/relay.py /etc/ggh-warmbase/policy.json "$backup/"
rollback() {
  set +e
  systemctl stop ggh-warmbase.service
  install -m 0644 -o root -g root "$backup/worker.py" /opt/ggh-warmbase/worker.py
  install -m 0644 -o root -g root "$backup/relay.py" /opt/ggh-warmbase/relay.py
  install -m 0644 -o root -g root "$backup/policy.json" /etc/ggh-warmbase/policy.json
  systemctl start ggh-warmbase.service
  echo GGH_NARROW_UPGRADE_ROLLED_BACK >&2
}
trap rollback ERR
systemctl stop ggh-warmbase.service
install -m 0644 -o root -g root "$dir/worker.py" /opt/ggh-warmbase/worker.py
install -m 0644 -o root -g root "$dir/relay.py" /opt/ggh-warmbase/relay.py
install -m 0644 -o root -g root "$dir/policy.json" /etc/ggh-warmbase/policy.json
systemctl start ggh-warmbase.service
ready=no
for _ in $(seq 1 30); do
  if test -S /run/ggh-warmbase/worker.sock &&
     runuser -u ggh-relay -- /usr/bin/python3 -I /opt/ggh-warmbase/relay.py --health; then
    ready=yes
    break
  fi
  sleep 1
done
test "$ready" = yes
trap - ERR
echo GGH_NARROW_SPINE_POLICY_READY
echo GGH_SHARED_FOUNDATION_AND_CONTAINERS_RETAINED
