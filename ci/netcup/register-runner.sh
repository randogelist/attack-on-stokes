#!/usr/bin/env bash
# Run interactively on the authorized root SSH shell.
# Obtain a fresh repository-scoped runner registration token from GitHub.
# The token is entered directly at the official config.sh prompt.
set -euo pipefail
test "$(id -u)" = 0
test "$(hostname -s)" = v2202607376101477840
systemctl is-active --quiet ggh-warmbase.service
test "$(id -Gn ggh-relay)" = ggh-relay
test "$(getent passwd ggh-relay | cut -d: -f6)" = /home/ggh-relay
runuser -u ggh-relay -- /usr/bin/python3 -I /opt/ggh-warmbase/relay.py --health
runner=/home/ggh-relay/actions-runner
version=2.338.2
archive="actions-runner-linux-x64-$version.tar.gz"
digest=baebf204307bac6193480852732f0aba2ae97b6c5597c244f4d5558390147c40
test ! -L "$runner"
if ! test -d "$runner"; then
  temp="$(mktemp -d /var/tmp/ggh-runner.XXXXXXXX)"
  trap 'rm -f -- "$temp/$archive"; rmdir -- "$temp"' EXIT
  chmod 0755 "$temp"
  curl --fail --location --proto '=https' --tlsv1.2 \
    "https://github.com/actions/runner/releases/download/v$version/$archive" \
    --output "$temp/$archive"
  printf '%s  %s\n' "$digest" "$temp/$archive" | sha256sum --check
  chmod 0644 "$temp/$archive"
  install -d -m 0750 -o ggh-relay -g ggh-relay "$runner"
  runuser -u ggh-relay -- tar -xzf "$temp/$archive" -C "$runner"
fi
test -x "$runner/config.sh" && test -x "$runner/run.sh"
if ! test -f "$runner/.runner"; then
  echo 'Get a fresh token from:'
  echo 'https://github.com/randogelist/attack-on-stokes/settings/actions/runners/new'
  echo 'Enter the token at the official runner prompt; never put it in chat or Git.'
  runuser -u ggh-relay -- bash -c \
    'cd "$1"; exec ./config.sh --url https://github.com/randogelist/attack-on-stokes --name ggh-netcup-01 --labels ggh-netcup-relay --work _work' \
    bash "$runner"
fi
runuser -u ggh-relay -- python3 -I -B - "$runner/.runner" <<'PY'
import json,sys
with open(sys.argv[1], encoding="utf-8-sig") as f:
    d=json.load(f)
assert d.get("agentName")=="ggh-netcup-01", "WRONG_RUNNER_NAME"
assert d.get("gitHubUrl","").rstrip("/").lower()=="https://github.com/randogelist/attack-on-stokes", "WRONG_RUNNER_REPOSITORY"
print("GGH_RUNNER_LOCAL_REGISTRATION_PRESENT")
PY
# Avoid executing the user-writable runner service installer as root.
unit=/etc/systemd/system/ggh-actions-relay.service
unit_tmp="$(mktemp)"
cat > "$unit_tmp" <<'UNIT'
[Unit]
Description=Repository-specific unprivileged GGH GitHub relay
After=network-online.target ggh-warmbase.service
Wants=network-online.target ggh-warmbase.service
[Service]
Type=simple
User=ggh-relay
Group=ggh-relay
WorkingDirectory=/home/ggh-relay/actions-runner
ExecStart=/home/ggh-relay/actions-runner/run.sh
Restart=always
RestartSec=10
NoNewPrivileges=yes
ProtectSystem=full
ProtectKernelTunables=yes
ProtectKernelModules=yes
RestrictSUIDSGID=yes
[Install]
WantedBy=multi-user.target
UNIT
if test -e "$unit" || test -L "$unit"; then
  test ! -L "$unit"
  cmp -s "$unit_tmp" "$unit" || {
    rm -f "$unit_tmp"
    echo GGH_RUNNER_UNIT_CONFLICT_REVIEW_REQUIRED >&2
    exit 1
  }
else
  install -m 0644 -o root -g root "$unit_tmp" "$unit"
fi
rm -f "$unit_tmp"
systemctl daemon-reload
systemctl enable --now ggh-actions-relay.service
systemctl is-active --quiet ggh-actions-relay.service
echo GGH_RUNNER_SERVICE_ACTIVE_CHECK_GITHUB_ONLINE
