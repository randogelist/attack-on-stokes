import CX_01_OZDI.Spine.R04k_ResolventConvergence

noncomputable section
namespace CX01OZDI
open scoped BigOperators

-- Candidate source; not elaborated.
theorem resolventWeight_eq_tsum (z : ℂ) (i : Index) :
    resolventWeight z i = ∑' n, resolventTerm z i n := rfl

theorem coefficient_resolvent_term (p : Poly) (z : ℂ) (n : ℕ) :
    coefficient p n / (1-z/(((n : ℂ)+1)^2)) =
      ∑ i ∈ p.vars, resolventTerm z i n * gradient p i := by
  classical
  unfold coefficient
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  unfold resolventTerm
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

theorem generatingDerivation_eval_functional (h : OZDI.Statement)
    (z : ℂ) (hz : 0 < z.im) (p : Poly) :
    generatingDerivation h z (nativeEval p) = PFunctional p z := by
  classical
  rw [generatingDerivation_eval_finite]
  simp only [resolventWeight_eq_tsum, ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun i hi => (resolventTerm_summable z hz i).mul_right (gradient p i))]
  unfold PFunctional
  apply tsum_congr
  intro n
  exact (coefficient_resolvent_term p z n).symm

theorem generatingDerivation_relation_zero (h : OZDI.Statement)
    (z : ℂ) (hz : 0 < z.im) (p : Poly) (hp : Relation p) :
    PFunctional p z = 0 := by
  have he : nativeEval p = 0 := by
    apply Subtype.ext
    change (nativeEval p : ℂ) = 0
    rw [nativeEval_coe]
    exact hp
  rw [← generatingDerivation_eval_functional h z hz p, he, map_zero]

end CX01OZDI
