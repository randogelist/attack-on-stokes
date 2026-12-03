#!/usr/bin/env bash
# Check the dimensional and domain extensions in their pinned native packages.
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
build() {
  local package=$1
  shift
  (cd "$root/$package" && lake build "$@")
}

build LeanCutout/CompilePackets/Spine \
  +Spine.Bridges.PriorityBaseDimensional:leanArts \
  +PriorityIdentities.PhasePowerPeriodic:leanArts
build PriorityBase/H0108 \
  +PriorityBase.DomainLocalization:leanArts \
  +PriorityBase.ExpandingData:leanArts \
  +PriorityBase.BoxActionScaling:leanArts \
  +PriorityBase.AscentShear:leanArts \
  +PriorityBase.CylinderNeighborhood:leanArts \
  +PriorityBase.TransverseResponse:leanArts \
  +PriorityBase.PeriodicWindowGluing:leanArts \
  +PriorityBase.DimensionalAscent:leanArts \
  +PriorityBase.DimensionalAction:leanArts \
  +PriorityBase.AllDimensionalDomain:leanArts \
  +PriorityBase.CriticalPath:leanArts \
  +PriorityBase.EnstrophyBootstrap:leanArts \
  +PriorityBase.LowModeAction:leanArts \
  +PriorityBase.PeriodicAscent:leanArts \
  +PriorityBase.PeriodicAscentInteraction:leanArts \
  +PriorityBase.DimensionalH0108:leanArts \
  +PriorityBase.DimensionalClassicalFront:leanArts \
  +PriorityBase.DimensionalSafeH1:leanArts \
  +PriorityBase.DimensionalEnstrophy:leanArts
build PriorityBase/CanonicalIdentities \
  +XRegular.QNSED:leanArts \
  +XRegular.QFAEquivalence3:leanArts \
  +XRegular.QFBEquivalence3:leanArts \
  +PriorityIdentities.DimensionalH1Sectors:leanArts \
  +PriorityIdentities.H1SectorThree:leanArts \
  +PriorityIdentities.FourierPhasePower:leanArts \
  +PriorityIdentities.PhasePowerEuclidean:leanArts \
  +PriorityIdentities.HelicalCrossSpectrum:leanArts
build LeanCutout/CompilePackets/AHVRPNT +AHVRPNTChecks.PriorityBase:leanArts
(cd "$root/LeanCutout/CompilePackets/AHVRPNT" && lake env lean "$root/PriorityBase/AHVRPNT/CharacterReconstruction.lean")
