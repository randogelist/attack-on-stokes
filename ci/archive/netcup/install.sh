#!/usr/bin/env bash
# From an exact reviewed checkout, in the designated root SSH shell.
# No Lean, compiler container creation or deletion during installation.
set -euo pipefail
test "$(id -u)" = 0
test "$(hostname -s)" = v2202607376101477840
dir="$(cd -- "$(dirname -- "$0")" && pwd -P)"
image=sha256:e26ea40a60ac33aa560df302b1d2c23f2eefdd275bca49354ee61244a0d4eb38
test "$(docker --host unix:///var/run/docker.sock image inspect --format '{{.Id}}' "$image")" = "$image"
# Parse only Python sources and shell syntax; no theorem process.
python3 -I -B - "$dir" <<'PY'
import ast, pathlib, sys
p = pathlib.Path(sys.argv[1])
for name in ("worker.py", "relay.py"):
    ast.parse((p / name).read_text(), filename=name)
print("GGH_PYTHON_SYNTAX=PASS")
PY
for script in preflight.sh install.sh register-runner.sh; do
  bash -n "$dir/$script"
done
if systemctl is-active --quiet ggh-warmbase.service; then
  for name in worker.py relay.py; do
    cmp -s "$dir/$name" "/opt/ggh-warmbase/$name" || {
      echo GGH_SERVICE_CHANGED_REVIEW_BEFORE_UPGRADE >&2
      exit 1
    }
  done
  cmp -s "$dir/policy.json" /etc/ggh-warmbase/policy.json
  cmp -s "$dir/ggh-warmbase.service" /etc/systemd/system/ggh-warmbase.service
  runuser -u ggh-relay -- /usr/bin/python3 -I /opt/ggh-warmbase/relay.py --health
  echo GGH_WORK_TEST_BROKER_ALREADY_READY
  exit 0
fi
if ! id ggh-relay >/dev/null 2>&1; then
  useradd --create-home --user-group --shell /bin/bash ggh-relay
fi
test "$(id -u ggh-relay)" != 0
test "$(id -Gn ggh-relay)" = ggh-relay
for p in /etc/ggh-warmbase /opt/ggh-warmbase /var/lib/ggh-warmbase; do
  test ! -L "$p"
done
install -d -m 0755 -o root -g root /opt/ggh-warmbase /etc/ggh-warmbase
install -d -m 0700 -o root -g root /var/lib/ggh-warmbase
put_new_or_identical() {
  local source="$1" destination="$2"
  if test -e "$destination" || test -L "$destination"; then
    test ! -L "$destination"
    cmp -s "$source" "$destination" || {
      echo GGH_EXISTING_INSTALLATION_REVIEW_REQUIRED >&2
      exit 1
    }
  else
    install -m 0644 -o root -g root "$source" "$destination"
  fi
}
for name in worker.py relay.py; do
  put_new_or_identical "$dir/$name" "/opt/ggh-warmbase/$name"
done
put_new_or_identical "$dir/policy.json" /etc/ggh-warmbase/policy.json
put_new_or_identical "$dir/ggh-warmbase.service" /etc/systemd/system/ggh-warmbase.service
systemctl daemon-reload
systemctl enable --now ggh-warmbase.service
for _ in $(seq 1 30); do
  if test -S /run/ggh-warmbase/worker.sock; then
    runuser -u ggh-relay -- /usr/bin/python3 -I /opt/ggh-warmbase/relay.py --health
    echo GGH_WORK_TEST_BROKER_READY
    exit 0
  fi
  sleep 1
done
echo GGH_BROKER_NOT_READY >&2
exit 1
