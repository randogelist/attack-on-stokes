#!/bin/bash
# Restore the two originals only. Never rebuild a theorem on a cache miss.
set -euo pipefail
umask 077
ulimit -c 0
driver=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd "$driver/../OZDI_asym"
tmod=OZDI_asym.ZETA_FRONTIER.main
zmod=OZDI_asym.ZETA_FRONTIER_ODD_SPECIALISATION.Spine.Scalars
troot=Secondgen.Admission.ZETA_FRONTIER
zroot=Secondgen.Admission.OZDIAsym.OddSpecialisation.jets_independent
export LEAN_SYSROOT=/opt/lean/toolchains/lean-4.33.0-linux
export LEAN_ABORT_ON_PANIC=1
lake=$LEAN_SYSROOT/bin/lake
lean=$LEAN_SYSROOT/bin/lean
fail() { echo "JOINT_STOP $*" >&2; exit 1; }
binding=$(perl -MJSON::PP -e '
  my $b = decode_json($ENV{LEANER_NATIVE_LEASE} // "{}");
  my $prefix = substr($ARGV[0],0,10);
  die "Require assigned joint DAG request on Leaner 1\n"
    unless ($b->{slot} // "") eq "01" && ($b->{source} // "") eq $ARGV[0]
      && ($b->{request} // "") =~ /\Aozdi-joint-dag-$prefix-e01-r[0-9]+\z/
      && $b->{run} && $b->{attempt};
  print join(" ", "JOINT_BINDING", map { "$_=$b->{$_}" } qw(request slot source run attempt));
' "$(git rev-parse --verify HEAD)")
[[ -x $lake && -x $lean && $(<lean-toolchain) == leanprover/lean4:v4.33.0 ]] || fail "toolchain"
prefix=/var/cache/leaner-e-attack-on-stokes/4.33.0--attack-on-stokes--slot-
[[ $LAKE_CACHE_DIR == "$prefix"[0-9][0-9]/lean-only ]] || fail "cache basis"
# Read existing object names, including the shared ExportDag and both proof trees.
while read -r oid path; do
    [[ $(git rev-parse --verify "HEAD:$path") == "$oid" ]] || fail "changed input $path"
done <"$driver/inputs.tsv"
state="$driver/.lake/joint"
mkdir -p "$state"
unset LAKE_ARTIFACT_CACHE LEAN_PATH LEAN_SRC_PATH
export LAKE_RESTORE_ARTIFACTS=true
restored() {
    local receipt="$state/$1.restored" obj
    obj=$(printf '%s' "$2" | tr . /)
    [[ -s $receipt && -s .lake/build/lib/lean/$obj.olean ]] && grep -Fxq -- "$binding" "$receipt"
}
probe() {
    local key=$1 mod=$2 rc
    if restored "$key" "$mod"; then return 0; fi
    echo "JOINT_PROBE $key $mod cache=$LAKE_CACHE_DIR no_build=true"
    if "$lake" --no-cache --offline --no-build build "+$mod:leanArts" >"$state/$key.log" 2>&1; then
        printf '%s\ncache=%s\n' "$binding" "$LAKE_CACHE_DIR" >"$state/$key.restored"
        restored "$key" "$mod" || fail "missing object $mod"
        echo "JOINT_RESTORED $key $mod"
    else
        rc=$?
        if (( rc != 3 )); then tail -n 25 "$state/$key.log" >&2; fail "cache probe $rc"; fi
        echo "JOINT_CACHE_MISS $key"
    fi
}
if [[ $# == 1 && $1 == --probe ]]; then
    probe T05 "$tmod"
    probe Z01 "$zmod"
    exit 0
fi
[[ $# == 0 && $LAKE_CACHE_DIR == "$prefix"01/lean-only ]] || fail "wrong action or slot"
restored T05 "$tmod" || fail "T05 cache miss"
restored Z01 "$zmod" || fail "Z01 cache miss"
out=$(mktemp -d "$HOME/OZDI_JOINT_DAG.XXXXXXXX")
trap 'echo "JOINT_STOP line=$LINENO diagnostics=$out" >&2' ERR
printf '%s\nT05=%s\nZ01=%s\n' "$binding" "$troot" "$zroot" | tee "$out/inputs.txt"
paths=$("$lake" --no-cache --offline env /usr/bin/printenv LEAN_PATH)
[[ -n $paths ]] || fail "empty LEAN_PATH"
view=$(mktemp -d "$state/view.XXXXXXXX")
perl "$driver/view.pl" "$view/lib" "$paths"
export LEAN_PATH="$view/lib:$paths"
# Independent full axiom readback, including the external boundary.
printf 'import %s\nimport %s\nset_option pp.width 1000\n#check %s\n#print axioms %s\n#check %s\n#print axioms %s\n' \
    "$tmod" "$zmod" "$troot" "$troot" "$zroot" "$zroot" |
    "$lean" --tstack=400000 --stdin | tee "$out/axioms.txt"
for root in "$troot" "$zroot"; do
    perl -0777 -e '
      my $r=shift; my $s=<>; $s =~ s/\s+/ /g;
      die "Axiom readback failed for $r\n" unless index($s, chr(39).$r.chr(39).
          " depends on axioms: [propext, Classical.choice, Quot.sound]") >= 0;
    ' "$root" "$out/axioms.txt"
done
extract() {
    local id=$1 mod=$2 root=$3
    "$lean" --tstack=400000 --run "$driver/../qqrh-erc/dag/ExportDag.lean" -- \
        "$mod" "$root" "$out/$id.partial" Init,Std,Lean,Mathlib
    perl "$driver/report.pl" "$out/$id.partial" "$id" "$mod" "$root"
    mv "$out/$id.partial" "$out/$id.json"
}
extract T05 "$tmod" "$troot"
extract Z01 "$zmod" "$zroot"
echo "JOINT_COMPLETE T05 Z01 directory=$out"
