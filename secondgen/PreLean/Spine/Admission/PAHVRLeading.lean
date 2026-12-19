import PreLean.Spine.Admission.PAtoms
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring

noncomputable section

open Filter
open scoped Topology

namespace Secondgen.Admission

/-- Only positivity and strict decrease of the nodes matter. This handles both
the ordinary moments and their binomial transform. -/
theorem gp_leading_limit_of_strictAnti (x : ℕ → ℝ) (hx : ∀ n, 0 < x n)
    (hanti : StrictAnti x) (b : ℕ → ℂ) (hb : Summable (fun n => ‖b n‖))
    (k : ℕ) (hk : ∀ n, n < k → b n = 0) :
    Tendsto (fun r : ℕ => (∑' n, b n * (x n : ℂ) ^ r) / (x k : ℂ) ^ r)
      atTop (𝓝 (b k)) := by
  let q (n : ℕ) : ℂ := (x n : ℂ) / (x k : ℂ)
  have hq : q k = 1 := div_self (Complex.ofReal_ne_zero.mpr (hx k).ne')
  have hlt (n : ℕ) (h : k < n) : ‖q n‖ < 1 := by
    unfold q
    rw [norm_div, Complex.norm_of_nonneg (hx n).le, Complex.norm_of_nonneg (hx k).le]
    exact (div_lt_one (hx k)).mpr (hanti h)
  have he (r : ℕ) : (∑' n, b n * (x n : ℂ) ^ r) / (x k : ℂ) ^ r =
      ∑' n, b n * q n ^ r := by
    rw [← tsum_div_const]
    apply tsum_congr
    intro n
    unfold q
    rw [div_pow, mul_div_assoc]
  have hlim : Tendsto (fun r : ℕ => ∑' n, b n * q n ^ r) atTop
      (𝓝 (∑' n, if n = k then b n else 0)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun (r n : ℕ) => b n * q n ^ r)
      (g := fun n => if n = k then b n else 0) hb ?_ ?_
    · intro n
      rcases lt_trichotomy n k with h | h | h
      · simp only [hk n h, zero_mul, if_neg h.ne]
        exact tendsto_const_nhds
      · subst n
        simp only [hq, one_pow, mul_one]
        exact tendsto_const_nhds
      · simpa only [if_neg h.ne', mul_zero] using
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hlt n h)).const_mul (b n)
    · refine Eventually.of_forall fun r n => ?_
      rcases lt_trichotomy n k with h | h | h
      · simp [hk n h]
      · subst n
        simp [hq]
      · rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hlt n h).le)
  simpa only [he, tsum_ite_eq] using hlim

/-- Dividing the moments by the power of the first remaining atom recovers its coefficient. -/
theorem gp_leading_limit (b : ℕ → ℂ) (hb : Summable (fun n => ‖b n‖))
    (k : ℕ) (hk : ∀ n, n < k → b n = 0) :
    Tendsto (fun r : ℕ => (∑' n, b n * (point n : ℂ) ^ r) / (point k : ℂ) ^ r)
      atTop (𝓝 (b k)) :=
  gp_leading_limit_of_strictAnti point (fun _ => by unfold point; positivity)
    point_strictAnti b hb k hk

end Secondgen.Admission
