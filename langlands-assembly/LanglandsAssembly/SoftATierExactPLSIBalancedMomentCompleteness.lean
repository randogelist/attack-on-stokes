import LanglandsAssembly.SoftATierExactPLSIRadialCompleteness

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierExactPLSIBalancedMomentCompleteness

open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure
open SoftATierExactPLSIRadialCompleteness

/-!
# Balanced Satake moment completeness

The radial-completeness frontier detects a global horizontal zero displacement
by one local Satake radius.  This module passes to a positive moment object
which cannot lose that radius through cancellation.

For every local Satake datum and power `k`, the balanced power mass contains
both the direct and reciprocal radial powers.  Under Ramanujan every summand is
exactly two, hence the mass is exactly twice the rank.  A global off-critical
zero detected by strict excess of this mass is therefore incompatible with
Ramanujan.

The completeness condition below is an explicit research interface.  No
selected inhabitant is asserted and no RH, Ramanujan, AHVRPNT-exhaustion, or
finite-arithmetic target is stored in it.
-/

/-- Positive balanced radial power mass.  Reciprocal powers make both inward
and outward radial displacement visible without using signed power traces. -/
def satakeBalancedPowerMass (S : SatakeDatum) (k : ℕ) : ℝ :=
  ∑ j : Fin S.rank,
    (‖S.alpha j‖ ^ (2 * k) + (‖S.alpha j‖⁻¹) ^ (2 * k))

/-- Ramanujan fixes every balanced power mass at the baseline `2 * rank`. -/
theorem SATAKE_BALANCED_POWER_MASS_OF_RAMANUJAN
    (S : SatakeDatum) (h : SatakeRamanujan S) (k : ℕ) :
    satakeBalancedPowerMass S k = 2 * (S.rank : ℝ) := by
  classical
  unfold SatakeRamanujan at h
  simp [satakeBalancedPowerMass, h, mul_comm]
  ring

/-- Every off-critical global zero forces strict excess of one selected local
balanced power mass over its Ramanujan baseline. -/
structure SatakeBalancedMomentCompleteness
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum) : Prop where
  detect :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
      ρ.re ≠ (1 : ℝ) / 2 →
        ∃ v : V, ∃ k : ℕ,
          2 * ((S v).rank : ℝ) < satakeBalancedPowerMass (S v) k

/-- Balanced-moment completeness turns local Ramanujan into global GrandRH-plus. -/
theorem RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_BALANCED_MOMENT_COMPLETENESS
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (C : SatakeBalancedMomentCompleteness F S)
    (hRamanujan : RAMANUJAN_GL S) :
    GRAND_RH_PLUS F := by
  intro D ρ hρ
  by_contra hne
  obtain ⟨v, k, hk⟩ := C.detect D ρ hρ hne
  have hmass :=
    SATAKE_BALANCED_POWER_MASS_OF_RAMANUJAN (S v) (hRamanujan v) k
  rw [hmass] at hk
  exact (lt_irrefl _ hk)

/--
Purely local amplification interface from a nonzero normalized radial
displacement to strict balanced-moment excess.  This is separated from the
global completeness statement so it can be proved once for finite Satake data.
-/
structure RadialToBalancedMomentAmplification
    {V : Type} (S : V → SatakeDatum) : Prop where
  amplify :
    ∀ v : V, ∀ j : Fin (S v).rank,
      0 < satakeRadialDisplacement (S v) j →
        ∃ k : ℕ,
          2 * ((S v).rank : ℝ) < satakeBalancedPowerMass (S v) k

/-- Radial completeness plus the local amplification lemma yields balanced
moment completeness. -/
def balancedMomentCompletenessOfRadialCompleteness
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (C : SatakeRadialCompleteness F S)
    (A : RadialToBalancedMomentAmplification S) :
    SatakeBalancedMomentCompleteness F S where
  detect := by
    intro D ρ hρ hne
    obtain ⟨v, j, hdetect⟩ := C.detect D ρ hρ
    have hglobal : 0 < |ρ.re - (1 : ℝ) / 2| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    have hradial : 0 < satakeRadialDisplacement (S v) j :=
      lt_of_lt_of_le hglobal hdetect
    obtain ⟨k, hk⟩ := A.amplify v j hradial
    exact ⟨v, k, hk⟩

/-- Existing HVR-Satake transport gives the forward direction; balanced-moment
completeness gives the reverse direction. -/
theorem GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_BALANCED_MOMENT_COMPLETENESS
    (M : ExactMasterBridgePackage)
    (C : SatakeBalancedMomentCompleteness langlandsFamily M.satake) :
    GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake := by
  constructor
  · exact GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
      exactHVR langlandsFamily M.satake M.hvrTransport
      M.centralCharacterUnitary
  · exact RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_BALANCED_MOMENT_COMPLETENESS
      langlandsFamily M.satake C

/-- Finite prime--Laguerre control and local Ramanujan become equivalent under
balanced-moment completeness. -/
theorem FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL
    (M : ExactMasterBridgePackage)
    (C : SatakeBalancedMomentCompleteness langlandsFamily M.satake) :
    FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake :=
  ((GRAND_RH_iff_finiteArithmeticBound
    M.arithmeticData M.arithmeticEquivalence).symm.trans
      (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
        M.arithmeticData langlandsFamily M.arithmeticAlignment).symm).trans
    (GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_BALANCED_MOMENT_COMPLETENESS M C)

/-- AHVRPNT universal resolvent exhaustion and local Ramanujan become
equivalent under balanced-moment completeness. -/
theorem AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL
    (M : ExactMasterBridgePackage)
    (C : SatakeBalancedMomentCompleteness langlandsFamily M.satake) :
    AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake :=
  ((AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI M.weightedReadout).trans
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      langlandsFamily M.globalAdapter)).trans
    (GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_BALANCED_MOMENT_COMPLETENESS M C)

/-- The three principal reverse formulations exposed simultaneously. -/
theorem BALANCED_MOMENT_COMPLETENESS_EQUIVALENCE_ATLAS
    (M : ExactMasterBridgePackage)
    (C : SatakeBalancedMomentCompleteness langlandsFamily M.satake) :
    (GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake) ∧
    (FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake) ∧
    (AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake) :=
  ⟨GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_BALANCED_MOMENT_COMPLETENESS M C,
    FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL M C,
    AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL M C⟩

end SoftATierExactPLSIBalancedMomentCompleteness
end LanglandsAssembly
