import FRONTIER_PRIME.Euler.IdealSeries

/-! Absolute convergence at 2 bounds the Dedekind zeta function along
the whole real ray from 2 onwards. -/

namespace FrontierPrime.Expanded
set_option autoImplicit false

theorem real_zeta_bound (K : Type) [Field K] [NumberField K] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → ‖NumberField.dedekindZeta K x‖ ≤ C := by
  have h₂ : 1 < (2 : ℂ).re := by norm_num
  have hM := (EP.hasSum_weight K (z := 2) h₂).summable.norm.hasSum
  refine ⟨max 1 (∑' I, ‖EP.weight K 2 I‖), le_max_left _ _, ?_⟩
  intro x hx
  have h : (2 : ℂ).re ≤ (x : ℂ).re := by simpa using hx
  have hz := EP.hasSum_weight K (z := (x : ℂ)) (h₂.trans_le h)
  refine (hz.norm_le_of_bounded hM ?_).trans (le_max_right _ _)
  intro I
  exact LSeries.norm_term_le_of_re_le_re (fun _ => 1) h (Ideal.absNorm I)

end FrontierPrime.Expanded
