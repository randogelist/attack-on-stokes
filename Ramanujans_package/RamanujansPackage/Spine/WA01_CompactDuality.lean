import RamanujansPackage.Spine.WX01_DirichletRSTestTransport

set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology
open LanglandsAssembly

namespace RamanujansPackage

/-- WA01: actual compact-test functional on a pole-free interval. The
existing Langlands compactWeightedCLM/sign-approximation construction is the
intended provider; extension to this actual RS response is not yet supplied. -/
structure RSCompactDuality (D : RSData) (I : SafeInterval D) where
  test : BoundedContinuousFunction ℝ ℝ → TestFunction
  functional : ℕ → BoundedContinuousFunction ℝ ℝ →L[ℝ] ℝ
  evaluate : ∀ X g, functional X g = rsStatistic D X (test g)
  norm_control : ∀ X : ℕ, 2 ≤ X →
    intervalL1 I (rsResponse D X) ≤ Real.pi * ‖functional X‖

/-- This receiver uses native Banach--Steinhaus, not an axiom asserting
uniform boundedness of the arithmetic response. -/
theorem RS_LOCAL_L1_OF_WEAK_TEST_BOUND
    (F : RSFamily) (h : RSWeakTestBound F)
    (P : ∀ (π : F.Representation) (I : SafeInterval (F.datum π)),
      RSCompactDuality (F.datum π) I) :
    RSLocalL1Bound F := by
  intro π I
  let D := P π I
  have hb : ∀ g : BoundedContinuousFunction ℝ ℝ,
      ∃ C : ℝ, ∀ X : ℕ, ‖D.functional X g‖ ≤ C := by
    intro g
    obtain ⟨C, _, hc⟩ := h π (D.test g)
    refine ⟨C, ?_⟩
    intro X
    rw [D.evaluate]
    simpa only [Real.norm_eq_abs] using hc X
  obtain ⟨C, hC⟩ := banach_steinhaus (g := D.functional) hb
  refine ⟨Real.pi * max C 0,
    mul_nonneg Real.pi_pos.le (le_max_right _ _), ?_⟩
  intro X hX
  exact (D.norm_control X hX).trans
    (mul_le_mul_of_nonneg_left ((hC X).trans (le_max_left _ _))
      Real.pi_pos.le)

/-- Exact conditional receiver for the frozen target. No RH-level conclusion
or target inhabitant occurs in either input provider. -/
theorem AHVRPNT_RS_SPECIALISATION_OF_TRANSPORT
    (F : RSFamily) (W : DirichletRSTestTransport F)
    (P : ∀ (π : F.Representation) (I : SafeInterval (F.datum π)),
      RSCompactDuality (F.datum π) I) :
    AHVRPNT_RS_SPECIALISATION F := by
  intro h
  exact RS_LOCAL_L1_OF_WEAK_TEST_BOUND F
    (RS_WEAK_TEST_BOUND_OF_TRANSPORT F W h) P

end RamanujansPackage
