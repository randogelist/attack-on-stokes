#!/bin/bash
# Called only by viaPairedDag in the native controller's process group.
set -euo pipefail
umask 077
ulimit -c 0
driver=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd "$driver/../../rh-red"
module=RHRed.FitRoute
root=RHRed.Twist.viaPaired
export LEAN_SYSROOT=/opt/lean/toolchains/lean-4.33.0-linux
export LEAN_ABORT_ON_PANIC=1
lake=$LEAN_SYSROOT/bin/lake
lean=$LEAN_SYSROOT/bin/lean
fail() { echo "VIA_DAG_STOP $*" >&2; exit 1; }
binding=$(perl -MJSON::PP -e '
  my $b = decode_json($ENV{LEANER_NATIVE_LEASE} // "{}");
  my $prefix = substr($ARGV[0],0,10);
  die "Require assigned viaPaired DAG request on worker 02\n"
    unless ($b->{slot} // "") eq "02" && ($b->{source} // "") eq $ARGV[0]
      && ($b->{request} // "") =~ /\Arhred-vpdag-$prefix-e02-r2\z/
      && $b->{run} && $b->{attempt};
  print join(" ", "VIA_DAG_BINDING", map { "$_=$b->{$_}" } qw(request slot source run attempt));
' "$(git rev-parse --verify HEAD)")
[[ -x $lake && -x $lean && $(<lean-toolchain) == leanprover/lean4:v4.33.0 ]] || fail "toolchain"
prefix=/var/cache/leaner-e-attack-on-stokes/4.33.0--attack-on-stokes--slot-
[[ $LAKE_CACHE_DIR == "$prefix"[0-9][0-9]/lean-only ]] || fail "unexpected cache basis"
# These are existing object IDs of the historical inputs. Read only the
# Git tree, without digesting files or requiring a history fetch.
pin=f69695f1ddb77f9ebf18c1a96d356a485b5d1889
while read -r oid path; do
    [[ $(git rev-parse --verify "HEAD:$path") == "$oid" ]] || fail "changed input $path"
done <"$driver/via-paired.inputs"
state="$driver/../.lake/via-paired-dag"
receipt="$state/restored"
mkdir -p "$state"
unset LAKE_ARTIFACT_CACHE LEAN_PATH LEAN_SRC_PATH
export LAKE_RESTORE_ARTIFACTS=true
olean=.lake/build/lib/lean/RHRed/FitRoute.olean
restored() { [[ -s $receipt && -s $olean ]] && grep -Fxq -- "$binding" "$receipt"; }
if [[ $# == 1 && $1 == --probe ]]; then
    # Only the CI controller selects eligible caches.
    if restored; then exit 0; fi
    echo "VIA_DAG_PROBE $module cache=$LAKE_CACHE_DIR no_build=true"
    if "$lake" --no-cache --offline --no-build build "+$module:leanArts" >"$state/probe.log" 2>&1; then
        [[ -s $olean ]] || fail "missing restored endpoint"
        printf '%s\ncache=%s\n' "$binding" "$LAKE_CACHE_DIR" >"$receipt"
        echo "VIA_DAG_RESTORED $module"
    else
        rc=$?
        if (( rc != 3 )); then tail -n 25 "$state/probe.log" >&2; fail "cache probe $rc"; fi
        echo "VIA_DAG_CACHE_MISS $module"
    fi
    exit 0
fi
[[ $# == 0 && $LAKE_CACHE_DIR == "$prefix"02/lean-only ]] || fail "wrong action or slot"
out=$(mktemp -d "$HOME/VIA_DAG.XXXXXXXX")
trap 'echo "VIA_DAG_STOP line=$LINENO diagnostics=$out" >&2' ERR
printf '%s\nproof=%s module=%s root=%s output=%s\n' "$binding" "$pin" "$module" "$root" "$out" | tee "$out/inputs.txt"
restored || fail "RHRed.FitRoute cache miss, no proof build permitted"
grep '^cache=' "$receipt" | tee -a "$out/inputs.txt"
# Equivalent to lake env lean, with the shared namespaces merged first.
paths=$("$lake" --no-cache --offline env /usr/bin/printenv LEAN_PATH)
[[ -n $paths ]] || fail "empty LEAN_PATH"
view=$(mktemp -d "$state/view.XXXXXXXX")
perl "$driver/../merge-imports.pl" "$view/lib" "$paths" 02 viaPaired
export LEAN_PATH="$view/lib:$paths"
"$lean" --tstack=400000 --run "$driver/ExportDag.lean" -- "$module" "$root" \
    "$out/dag.partial" Init,Std,Lean,Mathlib
mv "$out/dag.partial" "$out/dag.json"
perl "$driver/report.pl" "$out" declaration
# Check across the external graph boundary using Lean's own command.
printf 'import %s\n#check %s\n#print axioms %s\n' "$module" "$root" "$root" |
    "$lean" --tstack=400000 --stdin | tee "$out/axioms.txt"
grep -Fxq "$root : RiemannHypothesis" "$out/axioms.txt" || fail "type mismatch"
grep -Fxq "'$root' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/axioms.txt" ||
    fail "axioms differ from the original work check"
echo "VIA_DAG_COMPLETE declaration directory=$out"
