import LihWang.WX02.Spine.Survival
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
§43.1. Subtract the Taylor polynomial through degree four. The derivative
of the remainder is increasing on [0,1), by the mean value theorem.
The value at 1 follows separately from the convention 0 log 0 = 0.
-/

noncomputable section
namespace LihWang.WX02

def survivalPhi (x : ℝ) : ℝ := (1 - x) * Real.log (1 - x)

private def tangentRest (x : ℝ) : ℝ :=
  survivalPhi x + x - x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 / 12

private def tangentSlope (x : ℝ) : ℝ :=
  -Real.log (1 - x) - x - x ^ 2 / 2 - x ^ 3 / 3

private theorem tangent_deriv_eq {f : ℝ → ℝ} {p q x : ℝ}
    (h : HasDerivAt f p x) (he : p = q) : HasDerivAt f q x := by
  rw [← he]
  exact h

private theorem tangentRest_deriv (x : ℝ) (hx : x < 1) :
    HasDerivAt tangentRest (tangentSlope x) x := by
  have hi : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hm : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := hi.const_sub 1
  have hn : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  have hp : HasDerivAt survivalPhi (-1 - Real.log (1 - x)) x := by
    exact tangent_deriv_eq (hm.mul (hm.log hn)) (by field_simp <;> ring)
  have hd := (((hp.add hi).sub ((hi.pow 2).div_const 2)).sub
    ((hi.pow 3).div_const 6)).sub ((hi.pow 4).div_const 12)
  exact tangent_deriv_eq hd (by norm_num [tangentSlope] <;> ring)

private theorem tangentSlope_deriv (x : ℝ) (hx : x < 1) :
    HasDerivAt tangentSlope (x ^ 3 / (1 - x)) x := by
  have hi : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
  have hm : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := hi.const_sub 1
  have hn : 1 - x ≠ 0 := (sub_pos.mpr hx).ne'
  have hd := (((hm.log hn).neg.sub hi).sub ((hi.pow 2).div_const 2)).sub
    ((hi.pow 3).div_const 3)
  exact tangent_deriv_eq hd (by norm_num <;> field_simp <;> ring)

private theorem tangent_mvt {f f' : ℝ → ℝ}
    (hd : ∀ y : ℝ, y < 1 → HasDerivAt f (f' y) y)
    {a b : ℝ} (hab : a < b) (hb : b < 1) :
    ∃ c ∈ Set.Ioo a b, f' c * (b - a) = f b - f a := by
  have hc : ContinuousOn f (Set.Icc a b) := fun y hy =>
    (hd y (lt_of_le_of_lt hy.2 hb)).continuousAt.continuousWithinAt
  obtain ⟨c, hmem, he⟩ := exists_hasDerivAt_eq_slope f f' hab hc
    (fun y hy => hd y (lt_trans hy.2 hb))
  exact ⟨c, hmem, (eq_div_iff (sub_pos.mpr hab).ne').mp he⟩

private theorem tangentSlope_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < 1) :
    tangentSlope a ≤ tangentSlope b := by
  obtain ⟨c, hc, he⟩ := tangent_mvt (f' := fun y => y ^ 3 / (1 - y))
    tangentSlope_deriv hab hb
  apply sub_nonneg.mp
  rw [← he]
  exact mul_nonneg (div_nonneg (pow_nonneg (ha.trans hc.1.le) 3)
    (sub_nonneg.mpr (hc.2.trans hb).le)) (sub_nonneg.mpr hab.le)

private theorem tangentRest_bound {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : 0 ≤ x) (hx' : x < 1) :
    tangentSlope a * (x - a) ≤ tangentRest x - tangentRest a := by
  rcases lt_trichotomy x a with h | h | h
  · obtain ⟨c, hc, he⟩ := tangent_mvt (f' := tangentSlope) tangentRest_deriv h ha'
    have hs := tangentSlope_mono (hx.trans hc.1.le) hc.2 ha'
    have hi := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.le)
    rw [he] at hi
    simpa only [← mul_neg, neg_sub] using neg_le_neg hi
  · simp [h]
  · obtain ⟨c, hc, he⟩ := tangent_mvt (f' := tangentSlope) tangentRest_deriv h hx'
    have hs := tangentSlope_mono ha hc.1 (hc.2.trans hx')
    rw [← he]
    exact mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h.le)

/-- Quadratic tangent bound at an arbitrary center in [0,1). -/
theorem survivalPhi_tangent_at {a x : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (1 / 2 + a / 3 + a ^ 2 / 4) * (x - a) ^ 2 +
      (-1 - Real.log (1 - a)) * (x - a) ≤ survivalPhi x - survivalPhi a := by
  apply sub_nonneg.mp
  rcases hx'.lt_or_eq with h | h
  · have he : survivalPhi x - survivalPhi a -
        ((1 / 2 + a / 3 + a ^ 2 / 4) * (x - a) ^ 2 + (-1 - Real.log (1 - a)) * (x - a)) =
        (tangentRest x - tangentRest a - tangentSlope a * (x - a)) +
          (x / 6 + (x ^ 2 + 2 * a * x) / 12) * (x - a) ^ 2 := by
      unfold tangentRest tangentSlope
      ring
    rw [he]
    exact add_nonneg (sub_nonneg.mpr (tangentRest_bound ha ha' hx h)) (by positivity)
  · subst x
    have he : survivalPhi 1 - survivalPhi a -
        ((1 / 2 + a / 3 + a ^ 2 / 4) * (1 - a) ^ 2 + (-1 - Real.log (1 - a)) * (1 - a)) =
        (1 - a) * (1 / 2 + a / 6 + a ^ 2 / 12 + a ^ 3 / 4) := by
      simp only [survivalPhi, sub_self, zero_mul]
      ring
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr ha'.le) (by positivity)

/-- §43.1 with the stage coefficient from Survival. -/
theorem survivalPhi_tangent {r : ℕ} {x : ℝ}
    (hr : 2 ≤ r) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    gainCoeff r * (x - 1 / (r : ℝ)) ^ 2 +
        (-1 - Real.log (1 - 1 / (r : ℝ))) * (x - 1 / (r : ℝ)) ≤
      survivalPhi x - survivalPhi (1 / (r : ℝ)) := by
  have hr' : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (show 1 < r from hr)
  have hp : (0 : ℝ) < (r : ℝ) := zero_lt_one.trans hr'
  have ha : 1 / (r : ℝ) < 1 := (div_lt_iff₀ hp).mpr (by simpa using hr')
  have he : gainCoeff r = 1 / 2 + (1 / (r : ℝ)) / 3 + (1 / (r : ℝ)) ^ 2 / 4 := by
    unfold gainCoeff
    field_simp <;> ring
  rw [he]
  exact survivalPhi_tangent_at (by positivity) ha hx hx'

/-- A probability vector and the logarithmic identity with nonnegative
KL remainder suffice. Each coordinate is at most one by normalization. -/
theorem stage_gain_of_phi {ι : Type*} {s : Finset ι} {r : ℕ} {x : ι → ℝ} {kl G : ℝ}
    (hr : 2 ≤ r) (hc : s.card = r) (hx : ∑ i ∈ s, x i = 1)
    (h₀ : ∀ i ∈ s, 0 ≤ x i) (hkl : 0 ≤ kl)
    (hid : G = (∑ i ∈ s, (survivalPhi (x i) - survivalPhi (1 / (r : ℝ)))) + kl) :
    gainCoeff r * (∑ i ∈ s, (x i - 1 / (r : ℝ)) ^ 2) ≤ G := by
  classical
  refine stage_gain_of_tangents (φ := survivalPhi)
    (slope := -1 - Real.log (1 - 1 / (r : ℝ)))
    (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hr) hc hx hkl hid ?_
  intro i hi
  apply survivalPhi_tangent hr (h₀ i hi)
  calc
    x i ≤ ∑ j ∈ s, x j := Finset.single_le_sum h₀ hi
    _ = 1 := hx

end LihWang.WX02
end
