#!/bin/bash
# Called only by the explicit qqrhERC target, never by a proof import.
set -euo pipefail
umask 077
ulimit -c 0
meter=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd "$meter/../qqrh-part-a"
module=QQRH_PartA.Combined
proof=7d316c4857b7c5a8a52de1b62e7850e55833166c
cache_prefix=/var/cache/leaner-e-attack-on-stokes/4.33.0--attack-on-stokes--slot-
export LEAN_SYSROOT=/opt/lean/toolchains/lean-4.33.0-linux
export LEAN_ABORT_ON_PANIC=1
lake="$LEAN_SYSROOT/bin/lake"
exporter="$HOME/.local/bin/leanexport-4.33.0"
fail() { echo "QQRH_ERC_STOP $*" >&2; exit 1; }

binding=$(perl -MJSON::PP -e '
  my $b = decode_json($ENV{LEANER_NATIVE_LEASE} // "{}");
  my $slot = $b->{slot} // "";
  my $request = $b->{request} // "";
  die "Require assigned QQRH ERC worker and request\n"
    unless (($slot eq "01" && $request =~ /\Aqqrh-erc-opt-b-ab-(?:top-)?[a-f0-9]{10}-e01-r[0-9]+\z/)
         || ($slot eq "02" && $request =~ /\Aqqrh-erc-[a-z0-9-]+-e02-r[0-9]+\z/))
      && ($b->{source} // "") eq $ARGV[0] && $b->{run} && $b->{attempt};
  die "Request and source differ\n" unless index($request, substr($ARGV[0],0,10)."-e$slot-") >= 0;
  print join(" ", "QQRH_ERC_BINDING", map { "$_=$b->{$_}" } qw(request slot source run attempt));
' "$(git rev-parse --verify HEAD)")
slot=${binding#* slot=}
slot=${slot%% *}
receipt=$meter/.lake/qqrh-imports-$slot
leaf_dir=$meter/.lake/qqrh-leaf-$(git rev-parse --verify HEAD)
case "${1-}" in
  --probe-imports)
    [[ $slot == 01 ]] || exit 0
    case "$LAKE_CACHE_DIR" in
      "${cache_prefix}01/lean-only") donor=01 ;;
      "${cache_prefix}02/lean-only") donor=02 ;;
      *) exit 0 ;;
    esac
    ;;
  '') [[ $LAKE_CACHE_DIR == "${cache_prefix}$slot/lean-only" ]] || fail "expected assigned slot $slot cache" ;;
  *) fail "invalid action" ;;
esac
[[ -x "$lake" ]] || fail "need $lake"
[[ $(<lean-toolchain) == leanprover/lean4:v4.33.0 ]] || fail "toolchain mismatch"
# Look up existing directory IDs. Match the complete proof inputs, including
# the pinned foundation, even when unrelated research has advanced on main.
while read -r dir expected; do
  [[ $(git rev-parse --verify "HEAD:$dir") == "$expected" ]] || fail "proof tree differs in $dir"
done <<'INPUTS'
LeanCutout 29e1bd520e93b8bf93355931b32d2cca39d8818b
attack-on-primes 891e980f3e8bc5cfaa59d380ad7621d7658683c6
qqrh-part-a 7245ebb454ee6c640c9d1d9134922d53b6f88c99
qqrh-part-b e4150d0c473d087791b4346962d2e047363fec71
rh-red 790bd60cf75be1b14a6ea7e2b9c76c5f6521dbfa
INPUTS
unset LAKE_ARTIFACT_CACHE LEAN_PATH LEAN_SRC_PATH
export LAKE_RESTORE_ARTIFACTS=true
if [[ ${1-} == --probe-imports ]]; then
  mkdir -p "$meter/.lake"
  if [[ $donor == 02 ]]; then
    bash "$meter/checked-leaf.sh" restore "$leaf_dir" ||
      echo 'QQRH_LEAF_CACHE miss, check only the compact module'
  fi
  # Only the controller-selected cache is visible to the no-build restore.
  # After a donor probe CI detaches shared links in the private checkout.
  if [[ -s $receipt && -s .lake/build/lib/lean/QQRH_PartA/Combined.olean ]] &&
      grep -Fxq -- "$binding" "$receipt"; then exit 0; fi
  probe_log="$meter/.lake/qqrh-imports-$donor.log"
  echo "QQRH_CACHE_RESTORE slot=$slot cache=$donor target=$module mode=offline-no-build"
  if "$lake" --no-cache --offline --no-build build "+$module:leanArts" >"$probe_log" 2>&1; then
    [[ -s .lake/build/lib/lean/QQRH_PartA/Combined.olean ]] || fail "missing restored endpoint"
    printf '%s\ncache=%s\n' "$binding" "$donor" >"$receipt"
    echo "QQRH_IMPORTS_RESTORED slot=$slot cache=$donor target=$module"
  else
    rc=$?
    if (( rc == 3 )); then echo "QQRH_IMPORTS_MISS slot=$slot cache=$donor"; exit 0; fi
    tail -n 24 "$probe_log" >&2
    fail "import probe failed with exit $rc"
  fi
  exit 0
fi
out=$(mktemp -d "$HOME/QQRH_ERC.XXXXXXXX")
trap 'echo "QQRH_ERC_STOP line=$LINENO diagnostics=$out" >&2' ERR
printf '%s\nQQRH_ERC_INPUT module=%s proof=%s output=%s\n' "$binding" "$module" "$proof" "$out" | tee "$out/inputs.txt"

# Read the slot's compatible artifacts into this private checkout. A cache
# miss must stop this measurement without compiling any mathematical target.
if [[ $slot == 01 ]]; then
  [[ -s $receipt ]] && grep -Fxq -- "$binding" "$receipt" ||
    fail "no cache-only restore for this request"
  grep -Ex 'cache=0[12]' "$receipt" || fail "missing cache source"
else
  echo "QQRH_CACHE_RESTORE slot=$slot target=$module mode=offline-no-build"
  if ! "$lake" --no-cache --offline --no-build build "+$module:leanArts" >"$out/restore.log" 2>&1; then
    tail -n 24 "$out/restore.log" >&2
    fail "cache-only restore failed, see $out/restore.log"
  fi
fi
[[ -s .lake/build/lib/lean/QQRH_PartA/Combined.olean ]] || fail "no restored Combined.olean"
echo "QQRH_ERC_RESTORED $module"
if [[ $binding == "QQRH_ERC_BINDING request=qqrh-erc-opt-"* ]]; then
  source "$meter/compare.sh"
  exit 0
fi
if [[ ! -x "$exporter" ]]; then
  exporter=/usr/local/bin/leanexport-4.33.0
fi
if [[ ! -x "$exporter" ]]; then
  # The slot account need not have the interactive user's launcher. Build
  # only the pinned meter in a separate package with zero dependencies.
  exporter="$meter/lean4export/.lake/build/bin/lean4export"
  if ! (cd "$meter/lean4export" && "$lake" --no-cache --offline build lean4export) >"$out/tool.log" 2>&1; then
    tail -n 25 "$out/tool.log" >&2
    fail "pinned measurement tool build failed"
  fi
  echo "QQRH_ERC_TOOL leanprover/lean4export@15f6055e299ad5b89345e533cc2192f4cc00f659"
else
  echo "QQRH_ERC_TOOL installed=$exporter"
fi
[[ -x "$exporter" ]] || fail "missing pinned measurement tool"
printf 'EXPORTER=%s\n' "$exporter" >> "$out/inputs.txt"
cp "$meter/count-four.sh" "$out/"
# Obtain the exact project and dependency paths without adding the meter.
export_path=$("$lake" --no-cache --offline env /usr/bin/printenv LEAN_PATH)
[[ -n "$export_path" ]] || fail "empty LEAN_PATH"
view=$(mktemp -d "$meter/.lake/erc-view.XXXXXXXX")
perl "$meter/merge-imports.pl" "$view/lib" "$export_path" "$slot"
export LEAN_PATH="$view/lib:$export_path"
printf 'LEAN_PATH=%s\n' "$LEAN_PATH" >> "$out/inputs.txt"

for leaf in partAB unified; do
  theorem="QQRHPrimeRootArithmetic.PartA.$leaf"
  partial="$out/$leaf.partial"
  mkdir "$partial"
  started=$SECONDS
  if ! "$exporter" "$module" -- "$theorem" 2>"$out/$leaf.log" |
    split -l 1000000 -d -a 6 --filter='gzip -1c > "$FILE.gz"' - "$partial/part-"; then
    tail -n 20 "$out/$leaf.log" >&2
    fail "export failed for $theorem, see $out/$leaf.log"
  fi
  export_seconds=$((SECONDS - started))
  sizes=$(bash "$out/count-four.sh" "$partial")
  read -r lines bytes compressed parts <<<"$sizes"
  echo "QQRH_ERC_WC theorem=$theorem workers=4 records=$lines bytes=$bytes parts=$parts"
  gzip -dc -- "$partial"/part-*.gz | perl "$meter/records.pl" "$theorem" "$lines" "$bytes" "$compressed" >"$out/$leaf.counts"
  mv "$partial" "$out/$leaf"
  cat "$out/$leaf.counts"
  echo "QQRH_ERC_SAVED theorem=$theorem export_seconds=$export_seconds directory=$out/$leaf"
done
echo "QQRH_ERC_COMPLETE exports=2 directory=$out"
