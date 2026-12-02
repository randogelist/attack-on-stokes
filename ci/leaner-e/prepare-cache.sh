#!/usr/bin/env bash
# Run once as root in the Leaner distro. The twelve private Actions slots
# use separate Linux accounts. Grant them access to this project's cache.
set -euo pipefail

root=/var/cache/leaner-e-attack-on-stokes
if (( EUID != 0 )); then
  echo 'Run as root in the Leaner WSL distro.' >&2
  exit 1
fi

accounts=()
acl='u::rwx,g::---,o::---,d:u::rwx,d:g::---,d:o::---'
for slot in {1..12}; do
  unit=actions.runner.randogelist-test.Leaner
  if (( slot > 1 )); then
    printf -v unit '%s-%02d' "$unit" "$slot"
  fi
  account=$(systemctl show --property=User --value "$unit.service")
  uid=$(id -u -- "${account:?Missing runner account for $unit}")
  if (( uid == 0 )); then
    echo "Unexpected root runner in $unit.service" >&2
    exit 1
  fi
  accounts+=("$account")
  acl+=",u:$uid:rwx,d:u:$uid:rwx"
done

# Only the parent of this runner-writable tree is used by privileged code.
# Apply access and default ACLs on the cache root without traversing it.
if [[ -L $root || ( -e $root && ! -d $root ) ]]; then
  echo "Expected a directory at $root" >&2
  exit 1
fi
if [[ ! -d $root ]]; then
  install -d -m 0700 "$root"
fi
[[ $(stat -c %u "$root") == 0 ]] || { echo "Expected root to own $root" >&2; exit 1; }
printf 'a %s - - - - %s\n' "$root" "$acl" | systemd-tmpfiles --create -

# Check inherited permissions using a normal file created by slot 01.
writer=${accounts[0]}
probe=$(runuser -u "$writer" -- mktemp -d "$root/.access-XXXXXXXX")
cleanup() { runuser -u "$writer" -- rm -f -- "$probe/sample"; runuser -u "$writer" -- rmdir -- "$probe"; }
trap cleanup EXIT
runuser -u "$writer" -- chmod g+rwx "$probe"
runuser -u "$writer" -- sh -c 'printf "%s\n" cached > "$1/sample"' sh "$probe"
for account in "${accounts[@]}"; do
  runuser -u "$account" -- sh -ec 'test "$(cat "$1")" = cached && test -w "$1"' sh "$probe/sample"
done
echo "Shared cache access verified for all 12 runner accounts at $root"
