import LanglandsAssembly.SoftATierExactPLSICayleySatakeGramBridge

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierExactPLSIPositiveSatakeGramReduction

open ATierGrandRHStructural
open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIBalancedMomentAmplification
open SoftATierExactPLSISatakeGramEnergy
open SoftATierExactPLSICayleySatakeGramBridge

/-!
# Minimal positive Cayley-to-Satake Gram reduction

The exact identity

  cayleyDefect(Re rho) = c(D,rho) * E(S_v)

is stronger than needed for the Ramanujan-to-GrandRH direction.  The minimal
positive interface is

  0 <= cayleyDefect(Re rho) <= c(D,rho) * E(S_v),   0 <= c(D,rho),

where `E` is the fixed power-one Satake Gram trace.  Under Ramanujan the Gram
trace vanishes, so the Cayley defect is squeezed to zero.

This is the direct local analogue of `PositiveDedekindCayleyReduction`.  It
stores no target RH, Ramanujan, conservation, AHVRPNT, or finite-arithmetic
proposition.  The exact realization from the preceding module canonically
produces this weaker reduction.
-/

/-- Positive domination of every family Cayley defect by one selected local
Satake Gram energy. -/
structure PositiveCayleySatakeGramReduction
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum) where
  localIndex : F.Datum → ℂ → V
  scale : F.Datum → ℂ → ℝ
  scale_nonneg :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ → 0 ≤ scale D ρ
  dominate :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
        0 ≤ A.cayleyDefect ρ.re ∧
        A.cayleyDefect ρ.re ≤
          scale D ρ *
            satakeBalancedEnergy (S (localIndex D ρ))

/-- Vanishing of the selected Gram trace for a positive reduction. -/
def FamilyPositiveSatakeGramZeroLoss
    {A : IdentityPackage} {F : LanglandsFamily}
    {V : Type} {S : V → SatakeDatum}
    (R : PositiveCayleySatakeGramReduction A F S) : Prop :=
  ∀ D : F.Datum, ∀ ρ : ℂ,
    F.nontrivialZero D ρ →
      satakeBalancedEnergy (S (R.localIndex D ρ)) = 0

/-- An exact positive Gram identity canonically yields the minimal domination
interface. -/
def positiveReductionOfCayleySatakeGramRealization
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : CayleySatakeGramRealization A F S) :
    PositiveCayleySatakeGramReduction A F S where
  localIndex := R.localIndex
  scale := R.scale
  scale_nonneg := fun D ρ hρ => (R.scale_pos D ρ hρ).le
  dominate := by
    intro D ρ hρ
    rw [R.identify D ρ hρ]
    exact ⟨mul_nonneg (R.scale_pos D ρ hρ).le
      (SATAKE_BALANCED_ENERGY_NONNEG (S (R.localIndex D ρ))), le_rfl⟩

/-- Selected local Gram zero loss forces family Cayley zero loss. -/
theorem FAMILY_POSITIVE_SATAKE_GRAM_ZERO_LOSS_TO_CAYLEY_ZERO_LOSS
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : PositiveCayleySatakeGramReduction A F S)
    (hGram : FamilyPositiveSatakeGramZeroLoss R) :
    FamilyCayleyZeroLoss A F := by
  intro D ρ hρ
  obtain ⟨hnonneg, hupper⟩ := R.dominate D ρ hρ
  rw [hGram D ρ hρ, mul_zero] at hupper
  exact le_antisymm hupper hnonneg

/-- Selected local Gram zero loss therefore forces GrandRH-plus. -/
theorem FAMILY_POSITIVE_SATAKE_GRAM_ZERO_LOSS_TO_GRAND_RH_PLUS
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : PositiveCayleySatakeGramReduction A F S)
    (hGram : FamilyPositiveSatakeGramZeroLoss R) :
    GRAND_RH_PLUS F :=
  (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).2
    (FAMILY_POSITIVE_SATAKE_GRAM_ZERO_LOSS_TO_CAYLEY_ZERO_LOSS
      A F S R hGram)

/-- Global Ramanujan supplies the selected Gram zero-loss premise. -/
theorem RAMANUJAN_GL_TO_FAMILY_POSITIVE_SATAKE_GRAM_ZERO_LOSS
    {A : IdentityPackage} {F : LanglandsFamily}
    {V : Type} {S : V → SatakeDatum}
    (R : PositiveCayleySatakeGramReduction A F S)
    (hRamanujan : RAMANUJAN_GL S) :
    FamilyPositiveSatakeGramZeroLoss R := by
  intro D ρ hρ
  exact
    (SATAKE_BALANCED_ENERGY_EQ_ZERO_IFF_RAMANUJAN
      (S (R.localIndex D ρ))).2
        (hRamanujan (R.localIndex D ρ))

/-- The minimal positive reduction is sufficient for Ramanujan to imply
GrandRH-plus. -/
theorem RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_POSITIVE_SATAKE_GRAM_REDUCTION
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : PositiveCayleySatakeGramReduction A F S) :
    RAMANUJAN_GL S → GRAND_RH_PLUS F := by
  intro hRamanujan
  exact FAMILY_POSITIVE_SATAKE_GRAM_ZERO_LOSS_TO_GRAND_RH_PLUS
    A F S R
    (RAMANUJAN_GL_TO_FAMILY_POSITIVE_SATAKE_GRAM_ZERO_LOSS
      R hRamanujan)

/-- Positive domination also supplies the qualitative Gram-energy completeness
frontier. -/
def gramEnergyCompletenessOfPositiveSatakeGramReduction
    (A : IdentityPackage) (F : LanglandsFamily)
    {V : Type} (S : V → SatakeDatum)
    (R : PositiveCayleySatakeGramReduction A F S) :
    SatakeGramEnergyCompleteness F S where
  detect := by
    intro D ρ hρ hne
    refine ⟨R.localIndex D ρ, ?_⟩
    obtain ⟨hDefectNonneg, hupper⟩ := R.dominate D ρ hρ
    have hDefectNe : A.cayleyDefect ρ.re ≠ 0 := by
      intro hzero
      exact hne ((A.cayleyDefect_eq_zero_iff ρ.re).1 hzero)
    have hEnergyNe :
        satakeBalancedEnergy (S (R.localIndex D ρ)) ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at hupper
      exact hDefectNe (le_antisymm hupper hDefectNonneg)
    have hnonneg :=
      SATAKE_BALANCED_ENERGY_NONNEG (S (R.localIndex D ρ))
    rcases lt_or_eq_of_le hnonneg with hpos | hzero
    · exact hpos
    · exact False.elim (hEnergyNe hzero.symm)

/-- HVR-Satake gives GrandRH-plus to Ramanujan, while the minimal positive
reduction gives the reverse implication. -/
theorem GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_POSITIVE_SATAKE_GRAM_REDUCTION
    (M : ExactMasterBridgePackage)
    (R : PositiveCayleySatakeGramReduction
      cayleyIdentities langlandsFamily M.satake) :
    GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake := by
  constructor
  · exact GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
      exactHVR langlandsFamily M.satake M.hvrTransport
      M.centralCharacterUnitary
  · exact RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_POSITIVE_SATAKE_GRAM_REDUCTION
      cayleyIdentities langlandsFamily M.satake R

/-- Finite prime-Laguerre control is equivalent to Ramanujan under the minimal
positive Satake Gram reduction. -/
theorem FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL
    (M : ExactMasterBridgePackage)
    (R : PositiveCayleySatakeGramReduction
      cayleyIdentities langlandsFamily M.satake) :
    FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake :=
  ((GRAND_RH_iff_finiteArithmeticBound
    M.arithmeticData M.arithmeticEquivalence).symm.trans
      (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
        M.arithmeticData langlandsFamily M.arithmeticAlignment).symm).trans
    (GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_POSITIVE_SATAKE_GRAM_REDUCTION M R)

/-- AHVRPNT exhaustion is equivalent to Ramanujan under the same minimal
positive reduction. -/
theorem AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL
    (M : ExactMasterBridgePackage)
    (R : PositiveCayleySatakeGramReduction
      cayleyIdentities langlandsFamily M.satake) :
    AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake :=
  ((AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI M.weightedReadout).trans
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      langlandsFamily M.globalAdapter)).trans
    (GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_POSITIVE_SATAKE_GRAM_REDUCTION M R)

/-- Principal consequences of the minimal positive reduction. -/
theorem POSITIVE_SATAKE_GRAM_REDUCTION_EQUIVALENCE_ATLAS
    (M : ExactMasterBridgePackage)
    (R : PositiveCayleySatakeGramReduction
      cayleyIdentities langlandsFamily M.satake) :
    (GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake) ∧
    (FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake) :=
  ⟨GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_POSITIVE_SATAKE_GRAM_REDUCTION M R,
    FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL M R,
    AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL M R⟩

end SoftATierExactPLSIPositiveSatakeGramReduction
end LanglandsAssembly
