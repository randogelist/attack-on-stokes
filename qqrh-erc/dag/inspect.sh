#!/bin/bash
# Called only by qqrhDag04 in the native controller's process group.
set -euo pipefail
umask 077
ulimit -c 0
driver=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd "$driver/../../qqrh-part-a"
module=QQRH_PartA.Combined
root=QQRHPrimeRootArithmetic.PartA.partAB
export LEAN_SYSROOT=/opt/lean/toolchains/lean-4.33.0-linux
export LEAN_ABORT_ON_PANIC=1
lake=$LEAN_SYSROOT/bin/lake
lean=$LEAN_SYSROOT/bin/lean
fail() { echo "QQRH_DAG_STOP $*" >&2; exit 1; }
binding=$(perl -MJSON::PP -e '
  my $b = decode_json($ENV{LEANER_NATIVE_LEASE} // "{}");
  my $prefix = substr($ARGV[0],0,10);
  die "Require assigned QQRH DAG request on worker 04\n"
    unless ($b->{slot} // "") eq "04" && ($b->{source} // "") eq $ARGV[0]
      && ($b->{request} // "") =~ /\Aqqrh-dag-$prefix-e04-r[0-9]+\z/
      && $b->{run} && $b->{attempt};
  print join(" ", "QQRH_DAG_BINDING", map { "$_=$b->{$_}" } qw(request slot source run attempt));
' "$(git rev-parse --verify HEAD)")
[[ -x $lake && -x $lean && $(<lean-toolchain) == leanprover/lean4:v4.33.0 ]] || fail "toolchain"
prefix=/var/cache/leaner-e-attack-on-stokes/4.33.0--attack-on-stokes--slot-
[[ $LAKE_CACHE_DIR == "$prefix"[0-9][0-9]/lean-only ]] || fail "unexpected cache basis"
state="$driver/../.lake/qqrh-dag04"
receipt="$state/restored"
mkdir -p "$state"
unset LAKE_ARTIFACT_CACHE LEAN_PATH LEAN_SRC_PATH
export LAKE_RESTORE_ARTIFACTS=true
olean=.lake/build/lib/lean/QQRH_PartA/Combined.olean
restored() { [[ -s $receipt && -s $olean ]] && grep -Fxq -- "$binding" "$receipt"; }
if [[ $# == 1 && $1 == --probe ]]; then
    # CI selects the candidate, first the assigned cache, then at most one peer.
    if restored; then exit 0; fi
    echo "QQRH_DAG_PROBE $module cache=$LAKE_CACHE_DIR no_build=true"
    if "$lake" --no-cache --offline --no-build build "+$module:leanArts" >"$state/probe.log" 2>&1; then
        [[ -s $olean ]] || fail "missing restored endpoint"
        printf '%s\ncache=%s\n' "$binding" "$LAKE_CACHE_DIR" >"$receipt"
        echo "QQRH_DAG_RESTORED $module"
    else
        rc=$?
        if (( rc != 3 )); then tail -n 25 "$state/probe.log" >&2; fail "cache probe $rc"; fi
        echo "QQRH_DAG_CACHE_MISS $module"
    fi
    exit 0
fi
[[ $# == 0 && $LAKE_CACHE_DIR == "$prefix"04/lean-only ]] || fail "wrong action or slot"
out=$(mktemp -d "$HOME/QQRH_DAG.XXXXXXXX")
trap 'echo "QQRH_DAG_STOP line=$LINENO diagnostics=$out" >&2' ERR
printf '%s\nmodule=%s root=%s output=%s\n' "$binding" "$module" "$root" "$out" | tee "$out/inputs.txt"
# Compute the source inventory independently, whether the cache was warm or cold.
if perl "$driver/source-cone.pl" "$out"; then
    perl "$driver/report.pl" "$out" source
elif ! restored; then
    fail "source scan unavailable and no cache hit"
else
    echo "QQRH_DAG_SOURCE_INCOMPLETE"
fi
if ! restored; then
    [[ -s $out/import_dag.json ]] || fail "no import graph"
    echo "QQRH_DAG_COMPLETE source_only reason=cache_miss directory=$out"
    exit 0
fi
grep '^cache=' "$receipt" | tee -a "$out/inputs.txt"
# Equivalent to lake env lean, with the shared namespaces merged first.
paths=$("$lake" --no-cache --offline env /usr/bin/printenv LEAN_PATH)
[[ -n $paths ]] || fail "empty LEAN_PATH"
view=$(mktemp -d "$state/view.XXXXXXXX")
perl "$driver/../merge-imports.pl" "$view/lib" "$paths" 04
export LEAN_PATH="$view/lib:$paths"
"$lean" --tstack=400000 --run "$driver/ExportDag.lean" -- "$module" "$root" \
    "$out/dag.partial" Init,Std,Lean,Mathlib
mv "$out/dag.partial" "$out/dag.json"
perl "$driver/report.pl" "$out" declaration
# The skipped libraries may hide transitive axioms. Ask Lean independently.
printf 'import %s\n#check %s\n#print axioms %s\n' "$module" "$root" "$root" |
    "$lean" --tstack=400000 --stdin | tee "$out/axioms.txt"
echo "QQRH_DAG_COMPLETE declaration directory=$out"
