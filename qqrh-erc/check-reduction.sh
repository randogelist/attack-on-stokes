#!/bin/bash
# Proof check only. No export, benchmark or build fallback.
set -euo pipefail
umask 077
ulimit -c 0
here=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd "$here/../qqrh-part-a"
export LEAN_SYSROOT=/opt/lean/toolchains/lean-4.33.0-linux
export LEAN_ABORT_ON_PANIC=1
lake="$LEAN_SYSROOT/bin/lake"
stop() { echo "QQRH_REDUCE_STOP $*" >&2; exit 1; }

perl -MJSON::PP -e '
  my $b=decode_json($ENV{LEANER_NATIVE_LEASE} // "{}");
  die "Need the assigned QQRH reduction lease\n"
    unless ($b->{slot} // "") eq "02" && ($b->{request} // "") =~ /^qqrh-reduce-[a-z0-9-]+$/
      && ($b->{source} // "") eq $ARGV[0] && $b->{run} && $b->{attempt};
  print "QQRH_REDUCE_BINDING ", join(" ", map { "$_=$b->{$_}" } qw(request slot source run attempt)), "\n";
' "$(git rev-parse --verify HEAD)"
[[ $LAKE_CACHE_DIR == /var/cache/leaner-e-attack-on-stokes/4.33.0--attack-on-stokes--slot-02/lean-only ]] ||
  stop "expected Leaner 2 cache"
[[ $(<lean-toolchain) == leanprover/lean4:v4.33.0 ]] || stop "toolchain mismatch"
while read -r dir expected; do
  [[ $(git rev-parse --verify "HEAD:$dir") == "$expected" ]] || stop "proof input changed in $dir"
done <<'INPUTS'
LeanCutout 29e1bd520e93b8bf93355931b32d2cca39d8818b
attack-on-primes 891e980f3e8bc5cfaa59d380ad7621d7658683c6
qqrh-part-a 7245ebb454ee6c640c9d1d9134922d53b6f88c99
qqrh-part-b e4150d0c473d087791b4346962d2e047363fec71
rh-red 790bd60cf75be1b14a6ea7e2b9c76c5f6521dbfa
INPUTS
unset LAKE_ARTIFACT_CACHE LEAN_PATH LEAN_SRC_PATH
export LAKE_RESTORE_ARTIFACTS=true
view=$(mktemp -d "$here/.lake/reduction.XXXXXXXX")
restore_start=$(date +%s%3N)
echo 'QQRH_CACHE_RESTORE slot=02 target=QQRH_PartA.Combined mode=offline-no-build'
if ! "$lake" --no-cache --offline --no-build build +QQRH_PartA.Combined:leanArts >"$view/restore.log" 2>&1; then
  tail -n 24 "$view/restore.log" >&2
  stop "cache-only restore failed"
fi
paths_start=$(date +%s%3N)
paths=$("$lake" --no-cache --offline env /usr/bin/printenv LEAN_PATH)
perl "$here/merge-imports.pl" "$view/lib" "$paths"
echo 'QQRH_REDUCE_RESTORED QQRH_PartA.Combined'
cd "$here"
proof_start=$(date +%s%3N)
echo 'QQRH_CHECK_LEAF QQRHCompact.lean'
LEAN_PATH="$view/lib" "$LEAN_SYSROOT/bin/lean" --tstack=400000 -o "$view/QQRHCompact.olean" QQRHCompact.lean 2>&1 | tee "$view/proof.log"
proof_end=$(date +%s%3N)
[[ -s $view/QQRHCompact.olean ]] || stop 'missing QQRHCompact.olean'
grep -Fxq "'QQRHPrimeRootArithmetic.Compact.partAB' depends on axioms: [propext, Classical.choice, Quot.sound]" "$view/proof.log" ||
  stop 'missing or unexpected axiom report'
bash "$here/checked-leaf.sh" publish "$view" || echo 'QQRH_LEAF_CACHE unavailable, proof check succeeded'
echo "QQRH_REDUCE_PHASES restore_ms=$((paths_start - restore_start)) imports_ms=$((proof_start - paths_start)) proof_ms=$((proof_end - proof_start)) publish_ms=$(( $(date +%s%3N) - proof_end ))"
echo 'QQRH_REDUCE_CHECKED QQRHPrimeRootArithmetic.Compact.partAB'
