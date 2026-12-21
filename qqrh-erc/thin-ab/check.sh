#!/bin/bash
# Invoked by the explicit qqrhThinAB Lake action under the native controller.
set -euo pipefail
umask 077
ulimit -c 0
here=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd "$here/source/qqrh-part-a"
stop() { echo "QQRH_THIN_STOP $*" >&2; exit 1; }
export LEAN_SYSROOT=/opt/lean/toolchains/lean-4.33.0-linux
export LEAN_ABORT_ON_PANIC=1 LAKE_RESTORE_ARTIFACTS=true
unset LEAN_PATH LEAN_SRC_PATH
lake="$LEAN_SYSROOT/bin/lake"
[[ -x $lake && $(<lean-toolchain) == leanprover/lean4:v4.33.0 ]] || stop "toolchain mismatch"
native="$here/../../LeanCutout/NativeMathlib/Mathlib433"
perl -MJSON::PP -e '
  my $b = decode_json($ENV{LEANER_NATIVE_LEASE} // "{}");
  my $id = "qqrh-thin-ab-".substr($ARGV[0],0,12)."-e06-r1";
  die "Require assigned Thin A/B native lease\n"
    unless ($b->{slot} // "") eq "06" && ($b->{source} // "") eq $ARGV[0]
      && ($b->{request} // "") eq $id && $b->{run} && $b->{attempt};
  sub read_json { open my $f, "<", $_[0] or die "$_[0]: $!"; local $/; decode_json(<$f>) }
  my $a = read_json($ARGV[1]);
  my $p = read_json($ARGV[2]);
  my $j = JSON::PP->new->canonical;
  die "Incompatible external dependency pins\n"
    unless $a->{toolchain} eq $p->{toolchain} && keys(%{$a->{external_revisions}}) == 8
       && $j->encode($a->{external_revisions}) eq $j->encode($p->{revisions});
  print join(" ", "QQRH_THIN_BINDING", map { "$_=$b->{$_}" } qw(request slot source run attempt)), "\n";
' "$(git rev-parse --verify HEAD)" ../DEPENDENCIES.json "$native/SOURCE_PINS.json"

cache=/var/cache/leaner-e-attack-on-stokes/4.33.0--attack-on-stokes--slot-
case "${1-}" in
  --probe-imports)
    [[ $LAKE_CACHE_DIR == "$cache"[0-9][0-9]/lean-only ]] || stop "unexpected cache"
    unset LAKE_ARTIFACT_CACHE ;;
  '') [[ $LAKE_CACHE_DIR == "${cache}06/lean-only" ]] || stop "need slot 06 cache" ;;
  *) stop "invalid action" ;;
esac
mkdir -p "$here/.lake"
log="$here/.lake/thin-ab.log"
proof=(+QQRH_PartA.Combined:leanArts +QQRH_PartA.Audit:leanArts)
if [[ ${1-} == --probe-imports ]]; then
  # Lake can restore matching project artifacts as well as the imported library.
  # A miss lets the outer no-build action report code 3 to the controller.
  echo "QQRH_THIN_PROBE cache=$LAKE_CACHE_DIR"
  if "$lake" --no-cache --offline --no-build build "${proof[@]}" >"$log" 2>&1; then
    echo "QQRH_THIN_PROBE restored"
  else
    rc=$?
    if (( rc != 3 )); then tail -n 25 "$log" >&2; stop "probe exit $rc"; fi
    echo "QQRH_THIN_PROBE incomplete"
  fi
  exit 0
fi

# NativeMathlib433 is a path dependency. Require its entire used closure in
# the same Lake workspace and environment as the two requested proof modules.
imports=()
while IFS=$'\t' read -r mod callers; do
  [[ $mod != module ]] || continue
  [[ $mod =~ ^Mathlib[.][A-Za-z0-9_.]+$ ]] || stop "unexpected import $mod"
  imports+=("+$mod:leanArts")
done < ../EXTERNAL_IMPORTS.tsv
(( ${#imports[@]} == 587 )) || stop "import inventory mismatch"
start=$SECONDS
if ! "$lake" --no-cache --offline --no-build build "${imports[@]}" >"$log" 2>&1; then
  tail -n 25 "$log" >&2
  stop "required native Mathlib artifacts unavailable, proof build withheld"
fi
echo "QQRH_THIN_IMPORTS_READY direct=${#imports[@]} seconds=$((SECONDS-start))"
start=$SECONDS
"$lake" --no-cache --offline build "${proof[@]}" 2>&1 | tee "$log"
for module in Combined Audit; do
  [[ -s .lake/build/lib/lean/QQRH_PartA/$module.olean ]] || stop "missing $module.olean"
done
for decl in PartA.partA_score PartB.partB PartA.cofinal_of_project_cap PartA.partAB PartA.unified; do
  grep -Fq "'QQRHPrimeRootArithmetic.$decl' depends on axioms: [propext, Classical.choice, Quot.sound]" "$log" ||
    stop "missing or unexpected axiom report for $decl"
done
echo "QQRH_THIN_CHECKED Combined Audit seconds=$((SECONDS-start))"
