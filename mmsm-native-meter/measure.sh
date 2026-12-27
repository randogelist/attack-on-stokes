#!/bin/bash
# Called only by the assigned mmsmNativeDagERC action in the unified controller.
set -euo pipefail
umask 077
ulimit -c 0
driver=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd "$driver/../PriorityBase/MMSMPhysical"
meter="$driver/../qqrh-erc"
proof=fcc25b5581d67ffa21e187b0103b43eeddce72a0
module=MMSMPhysical.LocalNative.Deterministic.PW.main
root=MMSMPhysical.LocalNative.Deterministic.PW.equivalence
export LEAN_SYSROOT=/opt/lean/toolchains/lean-4.33.0-linux LEAN_ABORT_ON_PANIC=1
lake=$LEAN_SYSROOT/bin/lake
lean=$LEAN_SYSROOT/bin/lean
fail() { echo "MMSM_METER_STOP $*" >&2; exit 1; }

binding=$(perl -MJSON::PP -e '
  my $b = decode_json($ENV{LEANER_NATIVE_LEASE} // "{}");
  my $id = substr($ARGV[0],0,10);
  die "Require assigned MMSM native meter lease\n"
    unless ($b->{slot} // "") eq "02" && ($b->{source} // "") eq $ARGV[0]
      && ($b->{request} // "") =~ /\Ammsm-native-dag-erc-$id-e02-r[0-9]+\z/
      && $b->{run} && $b->{attempt};
  print join(" ", "MMSM_BINDING", map { "$_=$b->{$_}" } qw(request slot source run attempt));
' "$(git rev-parse --verify HEAD)")
[[ -x $lake && -x $lean && $(<lean-toolchain) == leanprover/lean4:v4.33.0 ]] || fail "toolchain"
prefix=/var/cache/leaner-e-attack-on-stokes/4.33.0--attack-on-stokes--slot-
[[ $LAKE_CACHE_DIR == "$prefix"[0-9][0-9]/lean-only ]] || fail "unexpected cache basis"
# Compare existing tree IDs, including the original mathematical and exporter sources.
while read -r oid path; do
    [[ $(git rev-parse --verify "HEAD:$path") == "$oid" ]] || fail "changed input $path"
done <"$driver/inputs.tsv"

state="$driver/.lake/meter"
mkdir -p "$state"
receipt="$state/restored"
obj=.lake/build/lib/lean/MMSMPhysical/LocalNative/Deterministic/PW/main.olean
unset LAKE_ARTIFACT_CACHE LEAN_PATH LEAN_SRC_PATH
export LAKE_RESTORE_ARTIFACTS=true
restored() { [[ -s $receipt && -s $obj ]] && grep -Fxq -- "$binding" "$receipt"; }
if [[ $# == 1 && $1 == --probe ]]; then
    if restored; then exit 0; fi
    echo "MMSM_PROBE module=$module cache=$LAKE_CACHE_DIR no_build=true"
    if "$lake" --no-cache --offline --no-build build "+$module:leanArts" >"$state/probe.log" 2>&1; then
        [[ -s $obj ]] || fail "missing restored endpoint"
        printf '%s\ncache=%s\n' "$binding" "$LAKE_CACHE_DIR" >"$receipt"
        echo "MMSM_RESTORED module=$module"
    else
        rc=$?
        if (( rc != 3 )); then tail -n 25 "$state/probe.log" >&2; fail "cache probe $rc"; fi
        echo "MMSM_CACHE_MISS $module"
    fi
    exit 0
fi
[[ $# == 0 && $LAKE_CACHE_DIR == "$prefix"02/lean-only ]] || fail "wrong action or slot"
restored || fail "no matching r15 restore, proof compilation disabled"
out=$(mktemp -d "$HOME/MMSM_NATIVE_METER.XXXXXXXX")
trap 'echo "MMSM_METER_STOP line=$LINENO diagnostics=$out" >&2' ERR
{
    cat "$receipt"
    printf 'proof=%s module=%s root=%s output=%s\n' "$proof" "$module" "$root" "$out"
    "$lean" --version
} | tee "$out/inputs.txt"
paths=$("$lake" --no-cache --offline env /usr/bin/printenv LEAN_PATH)
[[ -n $paths ]] || fail "empty LEAN_PATH"
printf 'LEAN_PATH=%s\n' "$paths" >>"$out/inputs.txt"
printf 'import %s\n#check %s\n#print axioms %s\n' "$module" "$root" "$root" |
    LEAN_PATH="$paths" "$lean" --tstack=400000 --stdin | tee "$out/axioms.txt"

dag() {
    local scope=$1 skip=$2
    echo "MMSM_DAG_START scope=$scope root=$root"
    LEAN_PATH="$paths" "$lean" --tstack=400000 --run "$meter/dag/ExportDag.lean" -- \
        "$module" "$root" "$out/$scope.partial" "$skip" | tee "$out/$scope.log"
    [[ -s $out/$scope.partial ]] || fail "missing $scope graph"
    mv "$out/$scope.partial" "$out/$scope.json"
}
dag project Init,Std,Lean,Mathlib
perl "$driver/dag.pl" "$module" "$root" "$out/project.json" >"$out/dag.txt"
tail -n +2 "$out/dag.txt"
head -n 1 "$out/dag.txt"

# The exporter is isolated from the theorem. Only this pinned standalone
# tool may be built on a tool cache miss. The mathematical paths stay untouched.
exporter="$meter/lean4export/.lake/build/bin/lean4export"
(
    cd "$meter/lean4export"
    if "$lake" --no-cache --offline --no-build build lean4export >"$out/tool-restore.log" 2>&1; then
        echo "MMSM_EXPORTER_RESTORED"
    else
        rc=$?
        if (( rc != 3 )); then tail -n 25 "$out/tool-restore.log" >&2; fail "tool probe $rc"; fi
        echo "MMSM_EXPORTER_BUILD standalone lean4export 3.1.0"
        "$lake" --no-cache --offline build lean4export >"$out/tool.log" 2>&1 ||
            { tail -n 30 "$out/tool.log" >&2; fail "exporter build"; }
    fi
)
[[ -x $exporter ]] || fail "missing exporter"
echo "MMSM_ERC_START module=$module root=$root"
if ! LEAN_PATH="$paths" "$exporter" "$module" -- "$root" 2>"$out/export.log" |
    gzip -1c >"$out/partial.gz"; then
    tail -n 25 "$out/export.log" >&2
    fail "export failed, see $out"
fi
sizes=$(gzip -dc "$out/partial.gz" | wc -l -c)
read -r lines bytes <<<"$sizes"
compressed=$(stat -c %s "$out/partial.gz")
echo "MMSM_ERC_READBACK lines=$lines raw_bytes=$bytes compressed_bytes=$compressed"
gzip -dc "$out/partial.gz" |
    perl "$driver/records.pl" "$root" "$lines" "$bytes" "$compressed" "$out/axioms.txt" >"$out/erc.txt"
mv "$out/partial.gz" "$out/theorem.jsonl.gz"
cat "$out/erc.txt"

# Full type/value closure, including all foundation modules, with no prefix cut.
dag full ""
perl "$driver/dag.pl" "$module" "$root" "$out/full.json" "$out/dag.txt" | tee "$out/full.txt"
echo "MMSM_METER_COMPLETE root=$root directory=$out"
