import RamanujansPackage.Spine.Contracts

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology BigOperators
open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff

namespace RamanujansPackage

theorem AX_DIRICHLET_TEST_BOUND_OF_AHVRPNT
    (h : AHVRPNT) (d : LiteralDirichletTest) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℕ, |d.sequence X| ≤ B := by
  letI : NeZero d.q := d.q_ne_zero
  have ht : Tendsto d.sequence atTop
      (𝓝 (zeroStatistic d.character d.test)) := by
    exact h d.q d.character d.primitive d.test
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).mp
    (Metric.isBounded_range_of_tendsto _ ht)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro X
  have hx := hC (d.sequence X) ⟨X, rfl⟩
  simpa only [Real.norm_eq_abs] using hx.trans (le_max_left C 0)

/-- Finite sums of bounded literal AHVRPNT test sequences are bounded. -/
theorem RS_WEAK_TEST_BOUND_OF_TRANSPORT
    (F : RSFamily) (W : DirichletRSTestTransport F) (h : AHVRPNT) :
    RSWeakTestBound F := by
  classical
  intro π f
  obtain ⟨m, d, E, hE, hdom⟩ := W π f
  choose B hB hbound using
    (fun i : Fin m => AX_DIRICHLET_TEST_BOUND_OF_AHVRPNT h (d i))
  refine ⟨E + ∑ i : Fin m, B i,
    add_nonneg hE (Finset.sum_nonneg (fun i _ => hB i)), ?_⟩
  intro X
  exact (hdom X).trans
    (add_le_add_left (Finset.sum_le_sum (fun i _ => hbound i X)) E)

end RamanujansPackage
