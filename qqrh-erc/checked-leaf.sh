#!/bin/bash
# Called only by the two leased actions. Cache a checked compact import on E.
# The consumer is allowed to see this entry only in the CI-selected 02 probe.
set -euo pipefail
umask 077
action=$1
view=$2
root=${LAKE_CACHE_DIR:?}
[[ $root == /var/cache/leaner-e-attack-on-stokes/4.33.0--attack-on-stokes--slot-02/lean-only ]]
[[ -d $root && ! -L $root && $(realpath "$root") == "$root" ]]
rev=$(git rev-parse --verify HEAD)
leaf=$(git rev-parse --verify HEAD:qqrh-erc/QQRHCompact.lean)
[[ $rev =~ ^[0-9a-f]{40}$ && $leaf =~ ^[0-9a-f]{40}$ ]]
entry="$root/qqrh-compact-v1-$rev"
owner=$(stat -c %u "$root")
expected="'QQRHPrimeRootArithmetic.Compact.partAB' depends on axioms: [propext, Classical.choice, Quot.sound]"
files=(QQRHCompact.olean QQRHCompact.olean.private QQRHCompact.olean.server QQRHCompact.ir)
stamp="QQRHCompact lean=4.33.0 tstack=400000 source=$rev leaf=$leaf"
# Only new, private staging paths are chmod'ed. Never edit existing cache items.
case $action in
  publish)
    [[ $owner == "$(id -u)" && -s $view/QQRHCompact.olean ]]
    grep -Fxq -- "$expected" "$view/proof.log"
    producer=$(perl -MJSON::PP -e '
      my $b=decode_json($ENV{LEANER_NATIVE_LEASE});
      die unless $b->{slot} eq "02" && $b->{source} eq $ARGV[0]
        && $b->{request} =~ /^qqrh-reduce-[a-f0-9]{10}-e02-r[0-9]+$/
        && $b->{run} =~ /^[0-9]+$/ && $b->{attempt} =~ /^[0-9]+$/;
      print join(" ", map { "$_=$b->{$_}" } qw(request run attempt));
    ' "$rev")
    [[ ! -e $entry && ! -L $entry ]] || { echo "QQRH_LEAF_CACHE already present"; exit 0; }
    temp=$(mktemp -d "$root/.qqrh-stage.XXXXXXXX")
    trap 'if [[ -d $temp ]]; then chmod u+w "$temp"; rm -rf -- "$temp"; fi' EXIT
    printf '%s\n%s\n%s\n' "$stamp" "$producer" "$expected" >"$temp/receipt"
    for f in "${files[@]}"; do
      [[ -s $view/$f ]] || continue
      cp -- "$view/$f" "$temp/$f"
      cmp -s -- "$view/$f" "$temp/$f"
      printf '%s %s\n' "$f" "$(stat -c %s "$temp/$f")" >>"$temp/receipt"
    done
    # Match the access envelope of this worker's existing cache directory.
    access=$(( 8#$(stat -c %a "$root") & 0555 ))
    chmod "$(printf '%o' "$((access & 0444))")" "$temp"/*
    chmod "$(printf '%o' "$access")" "$temp"
    mv -Tn -- "$temp" "$entry"
    [[ ! -d $temp ]]
    trap - EXIT
    echo "QQRH_LEAF_CACHED $producer source=$rev"
    ;;
  restore)
    [[ -d $entry && ! -e $view && ! -L $view ]]
    trusted() {
      [[ ! -L $1 && $(stat -c %u "$1") == "$owner" ]] &&
        (( (8#$(stat -c %a "$1") & 0222) == 0 ))
    }
    trusted "$entry"
    [[ -f $entry/receipt && -r $entry/receipt ]]
    trusted "$entry/receipt"
    mapfile -t lines < "$entry/receipt"
    [[ ${lines[0]} == "$stamp" && ${lines[2]} == "$expected" ]]
    [[ ${lines[1]} =~ ^request=qqrh-reduce-${rev:0:10}-e02-r[0-9]+\ run=[0-9]+\ attempt=[0-9]+$ ]]
    temp=$(mktemp -d "$view.XXXXXXXX")
    trap 'rm -rf -- "$temp"' EXIT
    count=0
    for f in "${files[@]}"; do
      [[ -e $entry/$f ]] || continue
      trusted "$entry/$f"
      [[ -f $entry/$f && -s $entry/$f ]]
      grep -Fxq -- "$f $(stat -c %s "$entry/$f")" "$entry/receipt"
      cp -- "$entry/$f" "$temp/$f"
      cmp -s -- "$entry/$f" "$temp/$f"
      count=$((count+1))
    done
    [[ -s $temp/QQRHCompact.olean && ${#lines[@]} == "$((3+count))" ]]
    cp -- "$entry/receipt" "$temp/receipt"
    mv -T -- "$temp" "$view"
    trap - EXIT
    echo "QQRH_LEAF_RESTORED ${lines[1]} source=$rev"
    ;;
  *) exit 2 ;;
esac
