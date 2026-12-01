#!/usr/bin/env bash
# Read-only: no Lean, Lake, new Docker container, or deletion.
set -euo pipefail
test "$(hostname -s)" = v2202607376101477840
test "$(id -u)" = 0
echo '=== NETCUP / RESOURCES ==='
hostname -s
free -h
df -h / /var/lib/docker
nproc
echo '=== EXISTING RUNNER SERVICES ==='
systemctl list-units --all 'actions.runner*' --no-pager
echo '=== PINNED ACCELERATED FOUNDATION ==='
image=sha256:e26ea40a60ac33aa560df302b1d2c23f2eefdd275bca49354ee61244a0d4eb38
if docker --host unix:///var/run/docker.sock image inspect --format '{{.Id}} {{.Size}}' "$image"; then
  echo GGH_FOUNDATION_IMAGE_PRESENT=YES
else
  echo GGH_FOUNDATION_IMAGE_PRESENT=NO
fi
echo '=== EXISTING GGH SERVICE ==='
systemctl is-active ggh-warmbase.service || true
docker --host unix:///var/run/docker.sock ps -a --filter label=io.ggh.owner=attack-on-stokes --format '{{.Names}} {{.Status}}'
echo GGH_PREFLIGHT_READ_ONLY_COMPLETE
