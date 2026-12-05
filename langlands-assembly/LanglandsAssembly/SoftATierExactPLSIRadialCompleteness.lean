import LanglandsAssembly.SoftATierExactPLSIReplacementSpine

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly
namespace SoftATierExactPLSIRadialCompleteness

open GrandRHArithmeticSkeleton
open PoissonLelongTopLevel
open PLSIAxiomatic
open SoftATierExactPLSIMasterClosure

/-!
# Satake radial completeness

The Euler-zero domination route in the replacement spine can be expressed more
arithmetically through Satake radii.  For a local parameter alpha at residue
cardinality q, the normalized radial displacement is

  |log |alpha|| / log q.

A global-to-local completeness condition says that every global zero
horizontal displacement is detected by one such local radial displacement.
Under Ramanujan every local radius is one, so every normalized radial
displacement vanishes and the global zero lies on the critical line.

This condition is still an explicit open research interface.  No inhabitant is
asserted here.
-/

/-- Normalized horizontal displacement carried by one Satake parameter. -/
def satakeRadialDisplacement
    (S : SatakeDatum) (j : Fin S.rank) : ℝ :=
  |Real.log ‖S.alpha j‖| / Real.log S.q

/-- Every global zero displacement is detected by an explicitly selected local
Satake radius. -/
structure SatakeRadialCompleteness
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum) : Prop where
  detect :
    ∀ D : F.Datum, ∀ ρ : ℂ,
      F.nontrivialZero D ρ →
        ∃ v : V, ∃ j : Fin (S v).rank,
          |ρ.re - (1 : ℝ) / 2| ≤
            satakeRadialDisplacement (S v) j

/-- Ramanujan plus radial completeness forces GrandRH-plus. -/
theorem RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_SATAKE_RADIAL_COMPLETENESS
    (F : LanglandsFamily) {V : Type} (S : V → SatakeDatum)
    (C : SatakeRadialCompleteness F S)
    (hRamanujan : RAMANUJAN_GL S) :
    GRAND_RH_PLUS F := by
  intro D ρ hρ
  obtain ⟨v, j, hdom⟩ := C.detect D ρ hρ
  have hradial : satakeRadialDisplacement (S v) j = 0 := by
    simp [satakeRadialDisplacement, hRamanujan v j]
  have habs : |ρ.re - (1 : ℝ) / 2| = 0 := by
    apply le_antisymm
    · simpa [hradial] using hdom
    · exact abs_nonneg _
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

/-- Existing HVR-Satake transport supplies GrandRH-plus -> Ramanujan; radial
completeness supplies the reverse implication. -/
theorem GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_SATAKE_RADIAL_COMPLETENESS
    (M : ExactMasterBridgePackage)
    (C : SatakeRadialCompleteness langlandsFamily M.satake) :
    GRAND_RH_PLUS langlandsFamily ↔ RAMANUJAN_GL M.satake := by
  constructor
  · exact GRAND_RH_TO_RAMANUJAN_OF_HVR_SATAKE_COFINAL_TRANSPORT
      exactHVR langlandsFamily M.satake M.hvrTransport
      M.centralCharacterUnitary
  · exact RAMANUJAN_GL_TO_GRAND_RH_PLUS_OF_SATAKE_RADIAL_COMPLETENESS
      langlandsFamily M.satake C

/-- Radial completeness turns finite prime--Laguerre control into Ramanujan and
conversely, through the already established arithmetic/GrandRH equivalence. -/
theorem FINITE_ARITHMETIC_BOUND_IFF_RAMANUJAN_GL
    (M : ExactMasterBridgePackage)
    (C : SatakeRadialCompleteness langlandsFamily M.satake) :
    FiniteArithmeticBound M.arithmeticData ↔ RAMANUJAN_GL M.satake :=
  ((GRAND_RH_iff_finiteArithmeticBound
    M.arithmeticData M.arithmeticEquivalence).symm.trans
      (GRAND_RH_PLUS_IFF_ARITHMETIC_GRAND_RH
        M.arithmeticData langlandsFamily M.arithmeticAlignment).symm).trans
    (GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_SATAKE_RADIAL_COMPLETENESS M C)

/-- The same route identifies AHVRPNT exhaustion with finite-place Ramanujan. -/
theorem AHVRPNT_EXHAUSTION_IFF_RAMANUJAN_GL
    (M : ExactMasterBridgePackage)
    (C : SatakeRadialCompleteness langlandsFamily M.satake) :
    AHVRPNTUniversalResolventExhaustion M.weightedReadout ↔
      RAMANUJAN_GL M.satake :=
  ((AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI M.weightedReadout).trans
    (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      langlandsFamily M.globalAdapter)).trans
    (GRAND_RH_PLUS_IFF_RAMANUJAN_GL_OF_SATAKE_RADIAL_COMPLETENESS M C)

end SoftATierExactPLSIRadialCompleteness
end LanglandsAssembly
