import LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierExactPLSICayleySatakeGramBridge

open ATierGrandRHStructural
open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSISatakeGramEnergy
open SoftATierExactPLSIBalancedMomentAmplification

/-!
# Cayley defect as a positive Satake Gram energy

The reduced Gram-energy frontier asks only that an off-critical global zero
produce one local Satake datum with positive balanced energy.  The more
constructive identity endpoint is

  cayleyDefect(Re rho) = c(D,rho) * E(S_v),   c(D,rho) > 0,

where

  E(S_v) = sum_j (|alpha_j| - |alpha_j|⁻¹)^2.

This is the direct positive-Gram realization suggested by the Cayley/QQRH
architecture.  It selects a local place and a positive scale for every global
zero, but stores no RH, Ramanujan, conservation, AHVRPNT-exhaustion, or finite
arithmetic target.

The identity immediately implies Gram-energy completeness.  It also identifies
family Cayley zero loss with vanishing of the selected Satake Gram trace, hence
with Ramanujan for the selected local witness.
-/

/-- A positive Gram realization of every family Cayley zero defect. -/
structure CayleySatakeGramRealization
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum) where
  localIndex : F.Datum → ℂ → V
  scale : F.Datum → ℂ → ℝ
  scale_pos :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ → 0 < scale D ρ
  identify :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
        A.cayleyDefect ρ.re =
          scale D ρ *
            satakeBalancedEnergy (S (localIndex D ρ))

/-- Vanishing of the selected local Gram trace at every family zero. -/
def FamilySatakeGramZeroLoss
    {A : IdentityPackage} {F : LanglandsFamily}
    {V : Type} {S : V → SatakeDatum}
    (R : CayleySatakeGramRealization A F S) : Prop :=
  ∀ D : F.Datum, ∀ ρ : ℂ,
    F.nontrivialZero D ρ →
      satakeBalancedEnergy (S (R.localIndex D ρ)) = 0

/-- Ramanujan for every local witness selected by the realization. -/
def FamilySelectedSatakeRamanujan
    {A : IdentityPackage} {F : LanglandsFamily}
    {V : Type} {S : V → SatakeDatum}
    (R : CayleySatakeGramRealization A F S) : Prop :=
  ∀ D : F.Datum, ∀ ρ : ℂ,
    F.nontrivialZero D ρ →
      SatakeRamanujan (S (R.localIndex D ρ))

/-- GrandRH-plus is exactly selected Satake Gram zero loss. -/
theorem GRAND_RH_PLUS_IFF_FAMILY_SATAKE_GRAM_ZERO_LOSS
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    GRAND_RH_PLUS F ↔ FamilySatakeGramZeroLoss R := by
  constructor
  · intro hGrand D ρ hρ
    have hDefect : A.cayleyDefect ρ.re = 0 :=
      (A.cayleyDefect_eq_zero_iff ρ.re).2
        (hGrand D ρ hρ)
    rw [R.identify D ρ hρ] at hDefect
    exact (mul_eq_zero.mp hDefect).resolve_left
      (ne_of_gt (R.scale_pos D ρ hρ))
  · intro hGram D ρ hρ
    apply (A.cayleyDefect_eq_zero_iff ρ.re).1
    rw [R.identify D ρ hρ, hGram D ρ hρ, mul_zero]

/-- Selected Gram zero loss is exactly selected local Ramanujan. -/
theorem FAMILY_SATAKE_GRAM_ZERO_LOSS_IFF_SELECTED_RAMANUJAN
    {A : IdentityPackage} {F : LanglandsFamily}
    {V : Type} {S : V → SatakeDatum}
    (R : CayleySatakeGramRealization A F S) :
    FamilySatakeGramZeroLoss R ↔
      FamilySelectedSatakeRamanujan R := by
  constructor
  · intro h D ρ hρ
    exact
      (SATAKE_BALANCED_ENERGY_EQ_ZERO_IFF_RAMANUJAN
        (S (R.localIndex D ρ))).1
          (h D ρ hρ)
  · intro h D ρ hρ
    exact
      (SATAKE_BALANCED_ENERGY_EQ_ZERO_IFF_RAMANUJAN
        (S (R.localIndex D ρ))).2
          (h D ρ hρ)

/-- GrandRH-plus is exactly Ramanujan for every selected local witness. -/
theorem GRAND_RH_PLUS_IFF_SELECTED_SATAKE_RAMANUJAN
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    GRAND_RH_PLUS F ↔ FamilySelectedSatakeRamanujan R :=
  (GRAND_RH_PLUS_IFF_FAMILY_SATAKE_GRAM_ZERO_LOSS A F S R).trans
    (FAMILY_SATAKE_GRAM_ZERO_LOSS_IFF_SELECTED_RAMANUJAN R)

/-- Family Cayley zero loss is exactly selected Satake Gram zero loss. -/
theorem FAMILY_CAYLEY_ZERO_LOSS_IFF_SATAKE_GRAM_ZERO_LOSS
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    FamilyCayleyZeroLoss A F ↔ FamilySatakeGramZeroLoss R :=
  (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).symm.trans
    (GRAND_RH_PLUS_IFF_FAMILY_SATAKE_GRAM_ZERO_LOSS A F S R)

/-- A positive Cayley/Gram identity canonically supplies the reduced global
Gram-energy completeness condition. -/
def gramEnergyCompletenessOfCayleySatakeGramRealization
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    SatakeGramEnergyCompleteness F S where
  detect := by
    intro D ρ hρ hne
    refine ⟨R.localIndex D ρ, ?_⟩
    have hDefectNe : A.cayleyDefect ρ.re ≠ 0 := by
      intro hzero
      exact hne ((A.cayleyDefect_eq_zero_iff ρ.re).1 hzero)
    have hEnergyNe :
        satakeBalancedEnergy (S (R.localIndex D ρ)) ≠ 0 := by
      intro hzero
      apply hDefectNe
      rw [R.identify D ρ hρ, hzero, mul_zero]
    have hnonneg :=
      SATAKE_BALANCED_ENERGY_NONNEG (S (R.localIndex D ρ))
    rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · exact hpos
    · exact False.elim (hEnergyNe hzero.symm)

/-- Ramanujan therefore implies GrandRH-plus through the exact positive Gram
identity. -/
theorem RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_CAYLEY_SATAKE_GRAM_REALIZATION
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    RAMANUJAN_GL S → GRAND_RH_PLUS F :=
  RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_GRAM_ENERGY_COMPLETENESS
    F S (gramEnergyCompletenessOfCayleySatakeGramRealization A F S R)

/-- Global PLSI conservation is exactly selected Satake Gram zero loss. -/
theorem GLOBAL_PLSI_CONSERVATION_IFF_SATAKE_GRAM_ZERO_LOSS
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (G : GlobalPLSIAdapter F.nontrivialZero)
    (R : CayleySatakeGramRealization A F S) :
    GlobalConservation G ↔ FamilySatakeGramZeroLoss R :=
  (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH F G).trans
    (GRAND_RH_PLUS_IFF_FAMILY_SATAKE_GRAM_ZERO_LOSS A F S R)

/-- Existing HVR-Satake transport plus the positive Gram realization gives the
full GrandRH/Ramanujan equivalence. -/
theorem GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_CAYLEY_SATAKE_GRAM_REALIZATION
    (M : ExactMasterBridgePackage)
    (R : CayleySatakeGramRealization
      cayleyIdentities langlandsFamily M.satake) :
    GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake :=
  GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_GRAM_ENERGY_COMPLETENESS
    M
    (gramEnergyCompletenessOfCayleySatakeGramRealization
      cayleyIdentities langlandsFamily M.satake R)

/-- Finite prime-Laguerre control is equivalent to Ramanujan under the exact
Cayley/Satake Gram realization. -/
theorem FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL
    (M : ExactMasterBridgePackage)
    (R : CayleySatakeGramRealization
      cayleyIdentities langlandsFamily M.satake) :
    FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake :=
  SoftATierExactPLSISatakeGramEnergy.
    FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL
      M
      (gramEnergyCompletenessOfCayleySatakeGramRealization
        cayleyIdentities langlandsFamily M.satake R)

/-- AHVRPNT exhaustion is equivalent to Ramanujan under the exact positive Gram
realization. -/
theorem AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL
    (M : ExactMasterBridgePackage)
    (R : CayleySatakeGramRealization
      cayleyIdentities langlandsFamily M.satake) :
    AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake :=
  SoftATierExactPLSISatakeGramEnergy.
    AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL
      M
      (gramEnergyCompletenessOfCayleySatakeGramRealization
        cayleyIdentities langlandsFamily M.satake R)

/-- The direct Cayley/PLSI/Gram/Ramanujan replacement atlas. -/
theorem CAYLEY_SATAKE_GRAM_EQUIVALENCE_ATLAS
    (M : ExactMasterBridgePackage)
    (R : CayleySatakeGramRealization
      cayleyIdentities langlandsFamily M.satake) :
    (FamilyCayleyZeroLoss cayleyIdentities langlandsFamily ↔
      FamilySatakeGramZeroLoss R) ∧
    (GlobalConservation M.globalAdapter ↔
      FamilySatakeGramZeroLoss R) ∧
    (GRAND_RH_PLUS langlandsFamily ↔
      FamilySelectedSatakeRamanujan R) ∧
    (GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake) ∧
    (FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake) :=
  ⟨FAMILY_CAYLEY_ZERO_LOSS_IFF_SATAKE_GRAM_ZERO_LOSS
      cayleyIdentities langlandsFamily M.satake R,
    GLOBAL_PLSI_CONSERVATION_IFF_SATAKE_GRAM_ZERO_LOSS
      cayleyIdentities langlandsFamily M.satake M.globalAdapter R,
    GRAND_RH_PLUS_IFF_SELECTED_SATAKE_RAMANUJAN
      cayleyIdentities langlandsFamily M.satake R,
    GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_CAYLEY_SATAKE_GRAM_REALIZATION M R,
    FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL M R,
    AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL M R⟩

end SoftATierExactPLSICayleySatakeGramBridge
end LanglandsAssembly
