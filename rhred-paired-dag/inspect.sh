#!/bin/bash
# Only the native inspection runs. A missing cached dependency stops the export.
set -euo pipefail
umask 077
ulimit -c 0
driver=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd "$driver/../rh-red"
module=RHRed.FitRoute
root=RHRed.Twist.viaPaired
export LEAN_SYSROOT=/opt/lean/toolchains/lean-4.33.0-linux
export LEAN_ABORT_ON_PANIC=1
lake=$LEAN_SYSROOT/bin/lake
lean=$LEAN_SYSROOT/bin/lean
fail() { echo "PAIRED_DAG_STOP $*" >&2; exit 1; }
binding=$(perl -MJSON::PP -e '
  my $b = decode_json($ENV{LEANER_NATIVE_LEASE} // "{}");
  my $prefix = substr($ARGV[0],0,10);
  die "Require assigned viaPaired DAG request on worker 03\n"
    unless ($b->{slot} // "") eq "03" && ($b->{source} // "") eq $ARGV[0]
      && ($b->{request} // "") =~ /\Arhred-paired-dag-$prefix-e03-r[0-9]+\z/
      && $b->{run} && $b->{attempt};
  print join(" ", "PAIRED_DAG_BINDING", map { "$_=$b->{$_}" } qw(request slot source run attempt));
' "$(git rev-parse --verify HEAD)")
[[ -x $lake && -x $lean && $(<lean-toolchain) == leanprover/lean4:v4.33.0 ]] || fail "toolchain"
prefix=/var/cache/leaner-e-attack-on-stokes/4.33.0--attack-on-stokes--slot-
[[ $LAKE_CACHE_DIR == "$prefix"[0-9][0-9]/lean-only ]] || fail "unexpected cache basis"
# Compare pre-existing Git object IDs from the original run, without reading build scratch.
while read -r expected file; do
    [[ $(git rev-parse --verify "HEAD:$file") == "$expected" ]] || fail "changed input $file"
done <"$driver/inputs.tsv"
state="$driver/.lake/paired03"
receipt="$state/restored"
mkdir -p "$state"
unset LAKE_ARTIFACT_CACHE LEAN_PATH LEAN_SRC_PATH
export LAKE_RESTORE_ARTIFACTS=true
olean=.lake/build/lib/lean/RHRed/FitRoute.olean
restored() { [[ -s $receipt && -s $olean ]] && grep -Fxq -- "$binding" "$receipt"; }
if [[ $# == 1 && $1 == --probe ]]; then
    # CI selects the candidate, first the assigned cache, then at most one peer.
    if restored; then exit 0; fi
    echo "PAIRED_DAG_PROBE $module cache=$LAKE_CACHE_DIR no_build=true"
    if "$lake" --no-cache --offline --no-build build "+$module:leanArts" >"$state/probe.log" 2>&1; then
        [[ -s $olean ]] || fail "missing restored endpoint"
        printf '%s\ncache=%s\n' "$binding" "$LAKE_CACHE_DIR" >"$receipt"
        echo "PAIRED_DAG_RESTORED $module"
    else
        rc=$?
        if (( rc != 3 )); then tail -n 25 "$state/probe.log" >&2; fail "cache probe $rc"; fi
        echo "PAIRED_DAG_CACHE_MISS $module"
    fi
    exit 0
fi
[[ $# == 0 && $LAKE_CACHE_DIR == "$prefix"03/lean-only ]] || fail "wrong action or slot"
if ! restored; then
    echo "PAIRED_DAG_CACHE_MISS $module final=true export=false rebuild=false"
    fail "no compatible restored FitRoute closure"
fi
out=$(mktemp -d "$HOME/RHRED_PAIRED_DAG.XXXXXXXX")
trap 'echo "PAIRED_DAG_STOP line=$LINENO diagnostics=$out" >&2' ERR
cat "$receipt" | tee "$out/inputs.txt"
echo "original=f69695f1ddb77f9ebf18c1a96d356a485b5d1889 module=$module root=$root output=$out" | tee -a "$out/inputs.txt"
paths=$("$lake" --no-cache --offline env /usr/bin/printenv LEAN_PATH)
[[ -n $paths ]] || fail "empty LEAN_PATH"
view=$(mktemp -d "$state/view.XXXXXXXX")
perl "$driver/view.pl" "$view/lib" "$paths"
export LEAN_PATH="$view/lib:$paths"
"$lean" --tstack=400000 --run "$driver/ExportPaired.lean" "$out/dag.partial" 2>&1 | tee "$out/export.log"
[[ -s $out/dag.partial ]] || fail "empty export"
grep -q '^PAIRED_GRAPH ' "$out/export.log" || fail "no endpoint receipt"
mv "$out/dag.partial" "$out/dag.json"
echo "PAIRED_DAG_COMPLETE graph=$out/dag.json"
