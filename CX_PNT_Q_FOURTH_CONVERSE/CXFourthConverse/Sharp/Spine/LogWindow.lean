import Mathlib

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

private theorem nonneg_from_zero (f g : ℝ → ℝ) (hf : f 0 = 0)
    (hd : ∀ u : ℝ, 0 ≤ u → HasDerivAt f (g u) u)
    (hg : ∀ u : ℝ, 0 ≤ u → 0 ≤ g u) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ f t := by
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc 0 t)
      (fun u hu => (hd u hu.1).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu).1).hasDerivWithinAt) ?_
    exact fun u hu => hg u (interior_subset hu).1
  rw [← hf]
  exact hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht

/-- The two remainders have derivatives u²/(1+u) and u³/(1+u). -/
theorem log_window_cubic (t : ℝ) (ht : 0 ≤ t) :
    t - t^2 / 2 ≤ Real.log (1+t) ∧
      Real.log (1+t) ≤ t - t^2 / 2 + t^3 / 3 := by
  have dlog (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt (fun y : ℝ => Real.log (1+y)) (1 / (1+u)) u :=
    ((hasDerivAt_id' u).const_add 1).log (show 1 + u ≠ 0 by positivity)
  have dquad (u : ℝ) :
      HasDerivAt (fun y : ℝ => y - y^2 / 2) (1-u) u := by
    have h := hasDerivAt_id' u
    refine (h.sub ((h.pow 2).div_const 2)).congr_deriv ?_
    norm_num <;> ring
  have dcube (u : ℝ) :
      HasDerivAt (fun y : ℝ => y^3 / 3) (u^2) u := by
    refine (((hasDerivAt_id' u).pow 3).div_const 3).congr_deriv ?_
    norm_num <;> ring
  constructor
  · apply sub_nonneg.mp
    refine nonneg_from_zero (fun u => Real.log (1+u) - (u - u^2 / 2))
      (fun u => u^2 / (1+u)) (by simp) ?_ (fun u hu => by positivity) t ht
    intro u hu
    refine ((dlog u hu).sub (dquad u)).congr_deriv ?_
    field_simp <;> ring
  · apply sub_nonneg.mp
    refine nonneg_from_zero (fun u => u - u^2 / 2 + u^3 / 3 - Real.log (1+u))
      (fun u => u^3 / (1+u)) (by simp) ?_ (fun u hu => by positivity) t ht
    intro u hu
    refine (((dquad u).add (dcube u)).sub (dlog u hu)).congr_deriv ?_
    field_simp <;> ring

theorem scaled_window (x : ℝ) (hx : 0 < x) :
    x^8/2 - x^6 ≤ x^10/8 * Real.log (1+4/x^2) ∧
      x^10/8 * Real.log (1+4/x^2) ≤ x^8/2 - x^6 + (8/3)*x^4 := by
  obtain ⟨hl, hu⟩ := log_window_cubic (4/x^2) (by positivity)
  have hp : 0 ≤ x^10/8 := by positivity
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hl hp)
    field_simp <;> ring
  · refine (mul_le_mul_of_nonneg_left hu hp).trans (le_of_eq ?_)
    field_simp <;> ring

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
