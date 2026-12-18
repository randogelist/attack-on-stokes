import AHVRPrimeMoments
import FDSN_OZDI_TRANSFER.PreLean.DAI.JointMomentBackend

/-!
# Actual principal AHVR moment attachment

This module attaches the principal-character prime-power moments from the
pinned AHVRPNT cutout to the existing PNT-DAI moment adapter. It does not
derive relation-sensitive annihilation. The only new source obligation is
the exact principal-character simplification in the moment record.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.DAI

open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open CX01OZDI
open scoped BigOperators

/-- The actual conductor-one AHVR prime-power moments, not an abstract
surrogate moment family. -/
def ahvrPrincipalMomentData : PrincipalAHVRMomentData where
  moment r s :=
    AHVR.PrimeReconstruction.primePowerMoment
      (1 : DirichletCharacter ℂ 1) r s
  moment_eq_dirichlet := by
    intro r s hs
    simp [AHVR.PrimeReconstruction.primePowerMoment,
      AHVR.PrimeReconstruction.logWeightedCoeff,
      AHVR.PrimeReconstruction.twistCoeff]

/-- Pointwise identification with the canonical principal von-Mangoldt
moment record used by the already existing joint backend. -/
theorem ahvrPrincipalMoment_eq_canonical (r : ℕ) (s : ℂ) :
    ahvrPrincipalMomentData.moment r s =
      canonicalPrincipalMomentData.moment r s := by
  simp [ahvrPrincipalMomentData, canonicalPrincipalMomentData,
    AHVR.PrimeReconstruction.primePowerMoment,
    AHVR.PrimeReconstruction.logWeightedCoeff,
    AHVR.PrimeReconstruction.twistCoeff]

/-- The existing finite-row reconstruction transfers to the actual AHVR
principal moment record by the pointwise source identification above. -/
theorem ahvrPrincipalMomentReconstruction :
    PGradientMomentReconstruction ahvrPrincipalMomentData := by
  intro P s hs
  have h := jointMomentReconstruction canonicalPrincipalMomentData P s hs
  have hMom :
      pGradientMomentCombination ahvrPrincipalMomentData P s =
        pGradientMomentCombination canonicalPrincipalMomentData P s := by
    unfold pGradientMomentCombination
    apply Finset.sum_congr rfl
    intro i hi
    rw [ahvrPrincipalMoment_eq_canonical]
  rw [hMom]
  exact h

#check ahvrPrincipalMomentData
#check ahvrPrincipalMoment_eq_canonical
#check ahvrPrincipalMomentReconstruction

#print axioms ahvrPrincipalMomentReconstruction

end FDSNOZDITransfer.PreLean.DAI
