#!/bin/bash
# Sourced only after measure.sh validates the slot, immutable input trees
# and a cache-only restore of the original Combined module.
set -euo pipefail

mode=compact
if [[ $binding == "QQRH_ERC_BINDING request=qqrh-erc-opt-b-ab-"* ]]; then
  mode=compact-ab
fi

prior='QQRH_ERC_BINDING request=qqrh-erc-10cdb554b8-e02-r3 slot=02 source=10cdb554b8aaa1f92421d16eaea323d36cdc5dfb run=50701465858 attempt=1'
for receipt in "$HOME"/QQRH_ERC.????????/inputs.txt; do
  [[ $mode == compact-ab ]] && break
  [[ -f "$receipt" ]] && grep -Fqx -- "$prior" "$receipt" || continue
  old=$(dirname "$receipt")
  for leaf in partAB unified; do
    if [[ -s "$old/$leaf.counts" && -d "$old/$leaf" ]]; then
      grep '^QQRH_ERC_RESULT ' "$old/$leaf.counts" | tee -a "$out/reference.log"
    else
      echo "QQRH_REFERENCE incomplete=$leaf"
    fi
  done
done

export_path=$("$lake" --no-cache --offline env /usr/bin/printenv LEAN_PATH)
[[ -n "$export_path" ]] || fail "empty LEAN_PATH"
view=$(mktemp -d "$meter/.lake/compare.XXXXXXXX")
perl "$meter/merge-imports.pl" "$view/lib" "$export_path" "$slot"
# The first path is absolute. Resolve relative Lake paths from the original cwd.
export_path=$(perl -MCwd=abs_path -e 'print join ":", map { abs_path($_) } grep { length && -d } split /:/, $ARGV[0]' "$export_path")
testpath="$view/lib:$export_path"

candidate=QQRHReduced
if [[ $binding == "QQRH_ERC_BINDING request=qqrh-erc-opt-b-"* ]]; then
  candidate=QQRHCompact
fi

# Reuse the matching native leaf if the selected donor supplied it. On a
# miss, the single compact file is the only mathematical source checked.
cd "$meter"
start=$(date +%s%3N)
if [[ $slot == 01 && $mode == compact-ab && -s $leaf_dir/QQRHCompact.olean && -f $leaf_dir/receipt ]]; then
  echo "QQRH_LEAF_REUSED $(sed -n '2p' "$leaf_dir/receipt")"
  for f in "$leaf_dir"/QQRHCompact.*; do
    cp -- "$f" "$view/"
    cmp -s -- "$f" "$view/${f##*/}"
  done
  sed -n '3p' "$leaf_dir/receipt" | tee "$out/leaf.log"
else
  echo "QQRH_CHECK_LEAF $candidate.lean"
  LEAN_PATH="$testpath" "$LEAN_SYSROOT/bin/lean" --tstack=400000 -o "$view/$candidate.olean" "$candidate.lean" 2>&1 | tee "$out/leaf.log"
fi
[[ -s "$view/$candidate.olean" ]] || fail "no reduced module"
echo "QQRH_LEAF module=$candidate elapsed_ms=$(( $(date +%s%3N) - start ))" | tee -a "$out/leaf.log"

# Isolated, offline tool package with no mathematical dependencies.
tools_start=$(date +%s%3N)
tool="$view/tool"
mkdir "$tool"
cp lean4export/{Export.lean,Main.lean,lakefile.toml,lake-manifest.json,lean-toolchain,LICENSE} "$tool/"
cp Compare.lean "$tool/"
flags=()
if [[ $binding == "QQRH_ERC_BINDING request=qqrh-erc-opt-b-ab-top-"* ]]; then
  flags=(--profile)
fi
perl record-sink.pl "${flags[@]}" <lean4export/Export.lean >"$tool/CountExport.lean"
cat >> "$tool/lakefile.toml" <<'TOML'

[[lean_lib]]
name = "CountExport"

[[lean_exe]]
name = "qqrhCount"
root = "Compare"
supportInterpreter = true
TOML
# A private tool package survives the CI checkout. Lake still checks the
# native outputs before each use. Never retain the math imports in it.
if [[ $slot == 01 && $mode == compact-ab ]]; then
  cache_home=$HOME/.qqrh-meter-4.33.0
  mkdir -p -m 700 -- "$cache_home"
  [[ -d $cache_home && ! -L $cache_home && -O $cache_home &&
     $(stat -c %a "$cache_home") == 700 ]] || fail "unsafe private meter path"
  # Read existing source object IDs. Compare the full generated inputs too.
  tool_ids=$(git -C "$meter" rev-parse HEAD:qqrh-erc/lean4export HEAD:qqrh-erc/record-sink.pl HEAD:qqrh-erc/Compare.lean HEAD:qqrh-erc/compare.sh)
  mapfile -t parts <<<"$tool_ids"
  [[ ${#parts[@]} == 4 ]] || fail "missing meter input"
  for k in "${parts[@]}"; do [[ $k =~ ^[0-9a-f]{40}$ ]] || fail "invalid meter input"; done
  key=$(IFS=-; echo "${parts[*]}")
  keep="$cache_home/$key-${#flags[@]}"
  if [[ ! -e $keep && ! -L $keep ]]; then
    stage=$(mktemp -d "$cache_home/.new.XXXXXXXX")
    cp -- "$tool"/* "$stage/"
    mv -Tn -- "$stage" "$keep"
    [[ ! -e $stage ]] || fail "overlapping meter creation"
    echo "QQRH_TOOL_PACKAGE new"
  else
    echo "QQRH_TOOL_PACKAGE existing"
  fi
  [[ -d $keep && ! -L $keep && -O $keep && $(stat -c %a "$keep") == 700 ]] ||
    fail "unsafe private meter package"
  for f in "$tool"/*; do
    dest="$keep/${f##*/}"
    [[ -f $dest && ! -L $dest && -O $dest ]] && cmp -s -- "$f" "$dest" ||
      fail "meter input differs: ${f##*/}"
  done
  [[ ! -L $keep/.lake && ( ! -e $keep/.lake || -O $keep/.lake ) ]] ||
    fail "unsafe meter output path"
  tool=$keep
fi
cd "$tool"
if "$lake" --no-cache --offline --no-build build lean4export qqrhCount >"$out/tool-restore.log" 2>&1; then
  echo 'QQRH_METER_RESTORED lean4export qqrhCount'
else
  result=$?
  if (( result != 3 )); then
    tail -n 30 "$out/tool-restore.log" >&2
    fail "counter restore failed with exit $result"
  fi
  echo 'QQRH_METER_MISS preparing only the two standalone tools offline'
  if ! "$lake" --no-cache --offline build lean4export qqrhCount >"$out/tool.log" 2>&1; then
    tail -n 40 "$out/tool.log" >&2
    fail "counter build failed"
  fi
fi
counter="$tool/.lake/build/bin/qqrhCount"
reference="$tool/.lake/build/bin/lean4export"
[[ -x $counter && -x $reference ]] || fail "missing counter or exporter"
# Two real single-theorem streams and a repeated selector after a different root.
"$counter" Init -- funext Nat.add_comm funext >"$out/control.log"
for thm in funext Nat.add_comm; do
  n=$("$reference" Init -- "$thm" | wc -l)
  [[ $n -gt 1 ]] || fail "empty fixture $thm"
  expected=1
  if [[ $thm == funext ]]; then expected=2; fi
  [[ $(grep -Fc "QQRH_COUNT theorem=$thm records=$n " "$out/control.log") == "$expected" ]] ||
    { cat "$out/control.log"; fail "fixture $thm expected $n"; }
  echo "QQRH_CONTROL theorem=$thm exporter=$n counter=$n repetitions=$expected"
done

# Use a single selector for the combined theorem unless both were requested.
echo "QQRH_TOOLS elapsed_ms=$(( $(date +%s%3N) - tools_start ))"
if [[ $candidate == QQRHCompact ]]; then
  roots=(QQRHPrimeRootArithmetic.Compact.partAB)
  if [[ $mode == compact ]]; then
    roots=(QQRHPrimeRootArithmetic.Compact.unified "${roots[@]}")
  fi
  if ! LEAN_PATH="$view:$testpath" "$counter" QQRH_PartA.Combined QQRHCompact -- \
      "${roots[@]}" 2>"$out/visit.log" | tee "$out/compare.log"; then
    tail -n 25 "$out/visit.log" >&2
    fail "compact count failed"
  fi
  sed '/^QQRH_COST /d' "$out/visit.log" >&2
  perl "$meter/compare.pl" "$out" "$mode" | tee "$out/deltas.log"
  if (( ${#flags[@]} )); then
    LC_ALL=C sort -k2,2nr "$out/visit.log" |
      awk '/^QQRH_COST / { if (++n <= 8) print "QQRH_LARGEST", $2, $3
        if (/QQRHPrimeRootArithmetic/ && ++q <= 12) print "QQRH_LOCAL", $2, $3
        if ($3 ~ /(^Data[.]|QQRHCompact[.].*Data[.]|^QQRHGrid[.])/ && ++g <= 16)
          print "QQRH_GRID_COST", $2, $3
        if ($3 ~ /^(RHRed|RHNative|AngularMaster|RHMaster|AWPIRH)[.]/ && ++u <= 8)
          print "QQRH_UPSTREAM_COST", $2, $3
      } END { if (!n) exit 1 }' | tee "$out/largest.log"
  fi
  echo "QQRH_COMPARISON_COMPLETE roots=${#roots[@]} directory=$out"
  return 0
fi

# Import both leaf modules, but start a new export state for each selector.
# Swap order across the two pairs to reduce bias from cold file access.
LEAN_PATH="$view:$testpath" "$counter" QQRH_PartA.Combined QQRHReduced -- \
  QQRHPrimeRootArithmetic.{PartA,Reduced}.unified \
  QQRHPrimeRootArithmetic.{Reduced,PartA}.partAB | tee "$out/compare.log"
perl "$meter/compare.pl" "$out" | tee "$out/deltas.log"
echo "QQRH_COMPARISON_COMPLETE roots=4 directory=$out"
