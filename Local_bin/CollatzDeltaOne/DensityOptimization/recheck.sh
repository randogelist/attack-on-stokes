#!/usr/bin/env bash
# Run from the isolated Local_bin/CollatzDeltaOne directory after restoring
# the pinned base and copying these sources to CollatzDeltaOne/Positive.
# The guard script is in the same folder as this script.
set -euo pipefail
script_dir="$(cd "$(dirname "$0")" && pwd)"
export LEAN_NUM_THREADS=6
export LEAN_PATH="$PWD/../../LeanCutout/NativeMathlib/Mathlib433/.lake/build/lib/lean:$PWD/.lake/build/lib/lean"
lean --version
names=(
  SharpScale
  SharpPrimitive
  SharpJoint
  SharpRate
  SharpBound
  SharpOrdinary
  LadderScale
  LadderStep
  LadderCert
  LadderBound
  IntervalLimit
  HarmonicLimit
  RidgePrice
  RidgeGap
  RidgeAssembly
  RidgeShort
  RidgePrune
  RidgeRecords
  EnergyCount
  EnergyCos
  EnergyVariance
  EnergySparse
  EnergyWindow
  EnergyWords
  EnergyDamp
  EnergyPath
  EnergyTail
  EnergyScale
  EnergyStep
  EnergyCert
  EnergyBound
  LayerFee
  LayerJoint
  LayerBound
)
for n in "${names[@]}"; do
  path="CollatzDeltaOne/Positive/$n"
  printf '\nChecking %s.lean\n' "$path"
  if grep -En '\b(sorry|admit|native_decide|axiom|unsafe)\b' "$path.lean"; then
    echo "Unexpected dependency or unchecked declaration in $path"
    exit 1
  fi
  timeout -k 5s 120s python3 "$script_dir/guard.py" nice -n 10 lean -j4 \
      -Dlinter.all=false -Dlinter.extra=false \
      -o ".lake/build/lib/lean/$path.olean" "$path.lean"
  printf 'PASS %s\n' "$n"
done
printf '\nAll %d modules passed.\n' "${#names[@]}"
