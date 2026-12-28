import Ramps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Source area of a unit strip

At fixed sum s, the available x coordinates form the intersection of two
intervals. Its length is an alternating sum of ramps at the four corners.
On a unit source square this length has one rising and one falling segment.
-/

noncomputable section
namespace Peng.Ramps

private lemma source_clip {x₀ x₁ : ℝ} (hx : x₀ ≤ x₁) (t : ℝ) :
    ramp (t-x₀) - ramp (t-x₁) = ramp (min x₁ t - x₀) := by
  unfold ramp
  rcases le_total t x₁ with h | h
  · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), sub_zero]
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr (hx.trans h)),
      max_eq_right (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr hx)]
    ring

private lemma source_intersection {d c : ℝ} (hdc : d ≤ c) (x₀ x₁ : ℝ) :
    ramp (min x₁ c - x₀) - ramp (min x₁ d - x₀) =
      ramp (min x₁ c - max x₀ d) := by
  unfold ramp
  rcases le_total x₁ d with h | h
  · rw [min_eq_left (h.trans hdc), min_eq_left h, sub_self,
      max_eq_left (sub_nonpos.mpr (h.trans (le_max_right x₀ d)))]
  rw [min_eq_right h]
  rcases le_total d x₀ with h₀ | h₀
  · rw [max_eq_left h₀, max_eq_left (sub_nonpos.mpr h₀), sub_zero]
  · have hm := le_min h hdc
    rw [max_eq_right h₀, max_eq_right (sub_nonneg.mpr (h₀.trans hm)),
      max_eq_right (sub_nonneg.mpr h₀), max_eq_right (sub_nonneg.mpr hm)]
    ring

/-- Length of the part of x+y=s in the rectangle, measured in the x coordinate. -/
theorem sourceSlice {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁) (s : ℝ) :
    ramp (min x₁ (s-y₀) - max x₀ (s-y₁)) =
      corners (fun x y => ramp (s-x-y)) x₀ x₁ y₀ y₁ := by
  symm
  dsimp only [corners]
  rw [sub_right_comm s x₀ y₀, sub_right_comm s x₁ y₀, sub_right_comm s x₀ y₁,
    sub_right_comm s x₁ y₁, sub_add, source_clip hx, source_clip hx]
  exact source_intersection (by linarith : s-y₁ ≤ s-y₀) _ _

private lemma rising_half (t : ℝ) :
    (∫ s : ℝ in t..t+1, s-t) = 1/2 := by
  rw [intervalIntegral.integral_sub (f := fun s : ℝ => s) (g := fun _ => t)
    (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma falling_half (t : ℝ) :
    (∫ s : ℝ in t..t+1, t+1-s) = 1/2 := by
  rw [intervalIntegral.integral_sub (f := fun _ => t+1) (g := fun s : ℝ => s)
    (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Each unit source square contributes area one half in its two incident
strips and zero in every other strip. -/
theorem sourceCell (j l k : ℕ) :
    (∫ s : ℝ in (k:ℝ)..(k:ℝ)+1,
      corners (fun x y => ramp (s-x-y)) j (j+1) l (l+1)) =
      if j+l=k ∨ j+l+1=k then (1:ℝ)/2 else 0 := by
  have he := sourceSlice (show (j:ℝ) ≤ j+1 by linarith) (show (l:ℝ) ≤ l+1 by linarith)
  have hk : (k:ℝ) ≤ k+1 := by linarith
  split_ifs with h
  · rcases h with h | h
    · have h₀ : (j:ℝ) + l = k := by exact_mod_cast h
      rw [← rising_half k]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hk]
      intro s hs
      obtain ⟨hs₀, hs₁⟩ := hs
      dsimp only
      rw [← he, min_eq_right (by linarith), max_eq_left (by linarith), ramp,
        max_eq_right (by linarith)]
      linarith
    · have h₁ : (j:ℝ) + l + 1 = k := by exact_mod_cast h
      rw [← falling_half k]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hk]
      intro s hs
      obtain ⟨hs₀, hs₁⟩ := hs
      dsimp only
      rw [← he, min_eq_left (by linarith), max_eq_right (by linarith), ramp,
        max_eq_right (by linarith)]
      linarith
  · rw [← intervalIntegral.integral_zero (a := (k:ℝ)) (b := (k:ℝ)+1) (E := ℝ)
      (μ := MeasureTheory.volume)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hk]
    intro s hs
    obtain ⟨hs₀, hs₁⟩ := hs
    dsimp only
    rw [← he, ramp]
    apply max_eq_left
    apply sub_nonpos.mpr
    rcases (show k+1 ≤ j+l ∨ j+l+2 ≤ k by omega) with hb | ha
    · have hb' : (k:ℝ)+1 ≤ j+l := by exact_mod_cast hb
      exact (min_le_right _ _).trans
        ((by linarith : s-l ≤ (j:ℝ)).trans (le_max_left _ _))
    · have ha' : (j:ℝ)+l+2 ≤ k := by exact_mod_cast ha
      exact (min_le_left _ _).trans
        ((by linarith : (j:ℝ)+1 ≤ s-(l+1)).trans (le_max_right _ _))

end Peng.Ramps
