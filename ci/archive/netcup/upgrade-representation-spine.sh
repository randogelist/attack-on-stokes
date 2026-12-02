#!/usr/bin/env bash
# Reviewed policy-only extension of the previously deployed GGH spine.
# No compiler execution, new privileges, container removal or cache eviction.
set -euo pipefail
test "$(id -u)" = 0
test "$(hostname -s)" = v2202607376101477840
dir="$(cd -- "$(dirname -- "$0")" && pwd -P)"
repo="$(git -C "$dir" rev-parse --show-toplevel)"
old=11edec697f7374b8734f1fb1c5ff4e57ee8db479
test "$(git -C "$repo" remote get-url origin)" = https://github.com/randogelist/attack-on-stokes.git
git -C "$repo" diff --quiet HEAD -- ci/netcup Spine GGH.lean
systemctl is-active --quiet ggh-warmbase.service
systemctl is-active --quiet ggh-actions-relay.service
policy=/etc/ggh-warmbase/policy.json
test -f "$policy" && test ! -L "$policy"
for name in worker.py relay.py; do
  dst=/opt/ggh-warmbase/$name
  test -f "$dst" && test ! -L "$dst"
  git -C "$repo" show "$old:ci/netcup/$name" | cmp -s - "$dst"
  cmp -s "$dst" "$dir/$name"
done
if cmp -s "$policy" "$dir/policy.json"; then
  runuser -u ggh-relay -- /usr/bin/python3 -I /opt/ggh-warmbase/relay.py --health
  echo GGH_REPRESENTATION_POLICY_ALREADY_READY
  exit 0
fi
git -C "$repo" show "$old:ci/netcup/policy.json" | cmp -s - "$policy"
python3 -I -B - "$policy" "$dir/policy.json" "$repo/Spine/ENDPOINTS.json" <<'PY'
import json,pathlib,sys
old,new,manifest=[json.loads(pathlib.Path(p).read_text()) for p in sys.argv[1:]]
assert len(old["modules"])==13 and len(old["endpoints"])==31
assert len(new["modules"])==15 and len(new["endpoints"])==44
assert old["endpoints"]==new["endpoints"][:31]
assert old["modules"][:-1]==new["modules"][:12]
assert new["modules"][-1]=="Spine.Main"
assert {k:v for k,v in old.items() if k not in ("modules","endpoints","imports")}=={k:v for k,v in new.items() if k not in ("modules","endpoints","imports")}
assert all(old["imports"][m]==new["imports"][m] for m in old["modules"][:-1])
assert new["imports"]["Spine.Main"][:len(old["imports"]["Spine.Main"])]==old["imports"]["Spine.Main"]
assert new["modules"]==manifest["modules"]
assert new["endpoints"]==[{k:e[k] for k in ("index","name","module")} for e in manifest["endpoints"]]
print("GGH_REPRESENTATION_POLICY_STATIC_PASS")
PY
exec 9>/var/lib/ggh-warmbase/worker.lock
flock -n 9 || { echo GGH_WORKER_BUSY_RETRY_AFTER_RUN; exit 1; }
python3 -I -B - <<'PY'
import json,pathlib
for p in pathlib.Path("/var/lib/ggh-warmbase/requests").glob("*/result.json"):
    if json.loads(p.read_text()).get("status") in ("QUEUED","RUNNING"):
        raise SystemExit("GGH_WORKER_HAS_PENDING_REQUEST")
PY
backup="$(mktemp -d /var/lib/ggh-warmbase/policy-backup.XXXXXXXX)"
chmod 0700 "$backup"
cp -p "$policy" "$backup/policy.json"
rollback() {
  set +e
  systemctl stop ggh-warmbase.service
  install -m 0644 -o root -g root "$backup/policy.json" "$policy"
  systemctl start ggh-warmbase.service
  echo GGH_REPRESENTATION_POLICY_ROLLED_BACK >&2
}
trap rollback ERR
systemctl stop ggh-warmbase.service
install -m 0644 -o root -g root "$dir/policy.json" "$policy"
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
echo GGH_REPRESENTATION_POLICY_READY
echo GGH_SHARED_FOUNDATION_AND_CONTAINERS_RETAINED
