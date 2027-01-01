#!/bin/bash
# Apply only to the temporary copy of the exact Foundation revision.
# The files started as hardlinks. Never write directly to an existing inode.
set -euo pipefail
export LC_ALL=C
work=$1
[[ $2 == b14a241be34ab9e6a268d5033f3924760f447c22 ]] || exit 1
[[ $work == "$PWD"/.lake/sources/.source.* && -d $work/CollatzPosDens && ! -L $work ]] || exit 1
script=$PWD/tools/backport.awk
cd "$work"
fixed=0
while IFS= read -r path; do
  [[ -f $path && ! -L $path && ! -e $path.tmp433 ]]
  awk -v file="$path" -f "$script" "$path" >"$path.tmp433"
  [[ -s $path.tmp433 ]]
  mv -T -- "$path.tmp433" "$path"
  fixed=$((fixed+1))
done <<'FILES'
CollatzPosDens/BlackSet/BkSignedFrac.lean
CollatzPosDens/Case3/C3CycInterval.lean
CollatzPosDens/Case3/C3Eprime.lean
CollatzPosDens/Case3/C3H17CapUp.lean
CollatzPosDens/Case3/C3H17Delta.lean
CollatzPosDens/Case3/C3H17Lip.lean
CollatzPosDens/Case3/C3H17Node.lean
CollatzPosDens/Case3/C3H17S.lean
CollatzPosDens/Case3/C3H17Tree.lean
CollatzPosDens/Case3/C3H17ValuesDataBase.lean
CollatzPosDens/Case3/C3H17ValuesDataConst.lean
CollatzPosDens/Case3/C3InitEvent.lean
CollatzPosDens/Case3/C3InitExceptionMass.lean
CollatzPosDens/Case3/C3PacketPotential.lean
CollatzPosDens/Case3/C3PascalSecondTail.lean
CollatzPosDens/Case3/C3StageNext.lean
CollatzPosDens/CharSum/ChBlockWeight.lean
CollatzPosDens/CharSum/ChEnvelopeRhs.lean
CollatzPosDens/CharSum/ChEnvelopeRhsRange.lean
CollatzPosDens/CharSum/ChExpCubic.lean
CollatzPosDens/CharSum/ChFactorPenalty.lean
CollatzPosDens/CharSum/ChFiber4Numeric.lean
CollatzPosDens/CharSum/ChPenalty.lean
CollatzPosDens/CharSum/ChQfinite.lean
CollatzPosDens/CharSum/ChRaw3Numeric.lean
CollatzPosDens/FiniteTransfer/TransferEstimate.lean
CollatzPosDens/FirstCrossing/FcCapSumProp.lean
CollatzPosDens/FirstCrossing/FcLateSurvival.lean
CollatzPosDens/FirstCrossing/FcMgf.lean
CollatzPosDens/FirstCrossing/FcTiltMaximal.lean
CollatzPosDens/FirstCrossing/FirstCrossingPrefixDisjoint.lean
CollatzPosDens/FirstCrossing/PhRatio.lean
CollatzPosDens/Mixing/MxShHypergeomPgf.lean
CollatzPosDens/Mixing/MxShLatticeSum.lean
CollatzPosDens/Mixing/MxShPatternBound.lean
CollatzPosDens/Mixing/MxTailStep.lean
CollatzPosDens/OrdinaryTime/CkLengthGuard.lean
CollatzPosDens/OrdinaryTime/CkScaleLast.lean
CollatzPosDens/OrdinaryTime/CkSourceGuard.lean
CollatzPosDens/Recipe/PhHhist.lean
CollatzPosDens/Recipe/PhQstarPower.lean
CollatzPosDens/Recipe/TailMargin.lean
CollatzPosDens/Recipe/TargetExp.lean
CollatzPosDens/Recipe/ZMargin.lean
CollatzPosDens/Renewal/RnBinomCentral.lean
CollatzPosDens/Renewal/RnCrossE.lean
CollatzPosDens/Renewal/RnCrossLaw.lean
CollatzPosDens/Renewal/RnCrossP.lean
CollatzPosDens/Renewal/RnGeom4.lean
CollatzPosDens/Renewal/RnHoldMass.lean
CollatzPosDens/Renewal/RnJointPgfValue.lean
CollatzPosDens/Renewal/RnMgfSummable.lean
CollatzPosDens/Renewal/RnPascal.lean
CollatzPosDens/Renewal/RnPascalTail.lean
CollatzPosDens/Renewal/RnPascalTotal.lean
CollatzPosDens/Renewal/RnRawMass.lean
CollatzPosDens/Renewal/RnStraddle.lean
CollatzPosDens/Seed/HistoryDetermined.lean
CollatzPosDens/Seed/S05LaterBlocksMass.lean
CollatzPosDens/Seed/S05OfflawCdf.lean
CollatzPosDens/Seed/S05OfflawIndex.lean
CollatzPosDens/StoppingTrace/TrCapFactor.lean
CollatzPosDens/StoppingTrace/TrCapUpper.lean
CollatzPosDens/StoppingTrace/TrEntryWord.lean
CollatzPosDens/StoppingTrace/TrFirstStopSet.lean
CollatzPosDens/StoppingTrace/TrLipConst.lean
CollatzPosDens/StoppingTrace/TrPrefixFreeMass.lean
CollatzPosDens/StoppingTrace/TrTreeCostLeaves.lean
CollatzPosDens/StoppingTrace/TrTreeLeafReward.lean
CollatzPosDens/StoppingTrace/TrZeroCutoff.lean
CollatzPosDens/Transfer/PrefixExtension.lean
CollatzPosDens/Transfer/PrefixFamilyLe.lean
CollatzPosDens/Transfer/RefDensity.lean
CollatzPosDens/Transfer/S02FarS.lean
CollatzPosDens/Transfer/S02Split.lean
Level/FormA/Cover.lean
FILES
[[ $fixed -eq 76 ]]
printf 'Adapted %d private Foundation modules for Lean 4.33.0\n' "$fixed"
