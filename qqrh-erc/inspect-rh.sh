#!/bin/bash
# Dedicated inspection. Fresh compact proof, warm Mathlib, six project imports.
set -euo pipefail
umask 077
ulimit -c 0
here=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd "$here/../qqrh-part-a"
export LEAN_SYSROOT=/opt/lean/toolchains/lean-4.33.0-linux
export LEAN_ABORT_ON_PANIC=1
lake="$LEAN_SYSROOT/bin/lake"
stop() { echo "QQRH_INSPECTION_STOP $*" >&2; exit 1; }

binding=$(perl -MJSON::PP -e '
  my $b=decode_json($ENV{LEANER_NATIVE_LEASE} // "{}");
  my $id=substr($ARGV[0],0,10);
  die "Require assigned inspection lease\n"
    unless ($b->{slot} // "") eq "03" && ($b->{request} // "") =~ /\Aqqrh-inspect-rh-$id-e03-r[0-9]+\z/
      && ($b->{source} // "") eq $ARGV[0] && $b->{run} && $b->{attempt};
  print "QQRH_INSPECTION_BINDING ", join(" ", map { "$_=$b->{$_}" } qw(request slot source run attempt));
' "$(git rev-parse --verify HEAD)")
cache_prefix=/var/cache/leaner-e-attack-on-stokes/4.33.0--attack-on-stokes--slot-
case "${1-}" in
  --probe-imports)
    [[ $LAKE_CACHE_DIR == "${cache_prefix}"[01][0-9]/lean-only ]] || exit 0 ;;
  '') [[ $LAKE_CACHE_DIR == "${cache_prefix}03/lean-only" ]] || stop "expected slot 03 cache" ;;
  *) stop "invalid action" ;;
esac
[[ $(<lean-toolchain) == leanprover/lean4:v4.33.0 ]] || stop "toolchain mismatch"
while read -r dir expected; do
  [[ $(git rev-parse --verify "HEAD:$dir") == "$expected" ]] || stop "proof input changed in $dir"
done <<'INPUTS'
LeanCutout 29e1bd520e93b8bf93355931b32d2cca39d8818b
attack-on-primes 891e980f3e8bc5cfaa59d380ad7621d7658683c6
qqrh-part-a 7245ebb454ee6c640c9d1d9134922d53b6f88c99
qqrh-part-b e4150d0c473d087791b4346962d2e047363fec71
rh-red 790bd60cf75be1b14a6ea7e2b9c76c5f6521dbfa
qqrh-erc/inspection/QQRHCompact.lean 7c588ba61bd47a302140883648fdfd007d9d932a
INPUTS
unset LAKE_ARTIFACT_CACHE LEAN_PATH LEAN_SRC_PATH
export LAKE_RESTORE_ARTIFACTS=true
mkdir -p "$here/.lake"
receipt="$here/.lake/inspect03.restore"
foundation="$here/../LeanCutout/NativeMathlib/Mathlib433/.lake/build/lib/lean/Mathlib.olean"
# Do not request QQRH_PartA.Combined or QQRH_PartB.main. These are separate endpoints.
imports=(+QQRH_PartB.Spine.AbelReduction:leanArts +QQRH_PartB.Spine.BudgetMain:leanArts
         +QQRH_PartB.Spine.TermProof:leanArts +RHNative.ZeroExclusion:leanArts
         +RHMaster.QQRHClosure:leanArts +PrimeRootInfinitude:leanArts)
if [[ ${1-} == --probe-imports ]]; then
  if [[ -s $receipt && -s $foundation ]] && grep -Fxq -- "$binding" "$receipt"; then exit 0; fi
  probe_log="$here/.lake/inspect03.restore.log"
  echo "QQRH_CACHE_RESTORE slot=03 cache=$LAKE_CACHE_DIR mode=offline-no-build modules=6"
  if "$lake" --no-cache --offline --no-build build +Mathlib:leanArts "${imports[@]}" >"$probe_log" 2>&1; then
    [[ -s $foundation ]] || stop "missing Mathlib object"
    printf '%s\ncache=%s\n' "$binding" "$LAKE_CACHE_DIR" >"$receipt"
    echo "QQRH_CACHE_RESTORED slot=03 cache=$LAKE_CACHE_DIR"
  else
    rc=$?
    tail -n 8 "$probe_log"
    [[ $rc == 3 ]] || stop "import probe failed with exit $rc"
    echo "QQRH_IMPORTS_MISS slot=03 cache=$LAKE_CACHE_DIR"
    if "$lake" --no-cache --offline --no-build build +Mathlib:leanArts >"$probe_log" 2>&1; then
      [[ -s $foundation ]] || stop "missing Mathlib object"
      echo "QQRH_WARM_MATHLIB cache=$LAKE_CACHE_DIR"
    else
      rc=$?
      tail -n 8 "$probe_log"
      [[ $rc == 3 ]] || stop "Mathlib probe failed with exit $rc"
    fi
  fi
  exit 0
fi
if [[ ! -s $receipt ]] || ! grep -Fxq -- "$binding" "$receipt"; then
  [[ -s $foundation ]] || stop "no compatible Mathlib from the controller probes"
  "$lake" --no-cache --offline --no-build build +Mathlib:leanArts || stop "Mathlib is not warm"
  # Keep all artifacts restored above in the request's private checkout.
  # RemoteAHVR explicitly enables caching even if the workspace disables it.
  # Its missing outputs must never be published over a shared read-only file.
  private_cache=$(mktemp -d "$LAKE_CACHE_DIR/qqrh-inspect-03.XXXXXXXX")
  echo "QQRH_RESOLVE_PROJECT_IMPORTS slot=03 count=6 Mathlib=warm private_cache=$private_cache"
  (
    export LAKE_CACHE_DIR="$private_cache" LAKE_ARTIFACT_CACHE=false
    "$lake" --no-cache --offline --no-build build +Mathlib:leanArts ||
      stop "private build would require a cold Mathlib"
    "$lake" --no-cache --offline build "${imports[@]}" || stop "required imports failed"
  )
  printf '%s\ncache=%s\nprivate_cache=%s\n' "$binding" "$LAKE_CACHE_DIR" "$private_cache" >"$receipt"
fi
out=$(mktemp -d "$HOME/QQRH_INSPECT.XXXXXXXX")
trap 'echo "QQRH_INSPECTION_STOP line=$LINENO diagnostics=$out" >&2' ERR
cat "$receipt" | tee "$out/inputs.txt"
echo "QQRH_INSPECTION_OUTPUT $out"
paths=$("$lake" --no-cache --offline env /usr/bin/printenv LEAN_PATH)
view=$(mktemp -d "$here/.lake/inspection.XXXXXXXX")
perl "$here/merge-imports.pl" "$view/lib" "$paths" 03
# This frozen source is the same blob as the initial request at 73d1771568c38cb85bec9b9f025cf8085f7a9de0.
cd "$here/inspection"
lean="$LEAN_SYSROOT/bin/lean"
echo 'QQRH_FRESH_PROOF QQRHCompact.lean'
LEAN_PATH="$view/lib" "$lean" --tstack=400000 -o "$view/QQRHCompact.olean" QQRHCompact.lean 2>&1 | tee "$out/proof.log"
[[ -s $view/QQRHCompact.olean ]] || stop 'missing fresh compact object'
[[ ! -e $view/QQRHCompact.olean.private && ! -e $view/QQRHCompact.olean.server ]] || stop "unexpected module parts"
cd "$here"
export LEAN_PATH="$view:$view/lib"
"$lean" --tstack=400000 -o "$view/QQRHExtractRH.olean" QQRHExtractRH.lean 2>&1 | tee "$out/extraction.log"
[[ -s $view/QQRHExtractRH.olean ]] || stop 'missing extracted object'
for th in QQRHGrid.cap QQRHPrimeRootArithmetic.Compact.reflectCap QQRHPrimeRootArithmetic.Compact.partAB QQRHInspection.extracted; do
  grep -Fxq "'$th' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/extraction.log" ||
    stop "missing or unexpected axiom report for $th"
done
"$lean" --tstack=400000 --run InspectRH.lean "$view/QQRHCompact.olean" "$out/partAB.partial" 2>&1 | tee "$out/replay.log"
grep -q '^QQRH_GRAPH nodes=' "$out/replay.log" || stop "missing graph summary"
[[ -s $out/partAB.partial ]] || stop "missing graph"
mv "$out/partAB.partial" "$out/partAB.json"
echo "QQRH_INSPECTION_COMPLETE QQRHPrimeRootArithmetic.Compact.partAB graph=$out/partAB.json"
