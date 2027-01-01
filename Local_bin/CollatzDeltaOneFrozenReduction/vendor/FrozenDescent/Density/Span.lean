/- Adapted from Level.Descent.Density.Span by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Pin

/-! For one pinned value and elapsed time the input interval bounds the odd count. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival

variable {x y z t : ℕ} {S : Finset ℕ}

theorem count_span (hz : 128 ≤ z) (hx : Pinned z t x) (hy : Pinned z t y) :
    oddCount y t < oddCount x t + 12620 := by
  have hl : gain y t * 2 ^ 218000 ≤ (z : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hy.2.1) (gain_pos y t).le)
      hy.2.2.2.2.1
  have hu : (z : ℝ) ≤ gain x t * 2 ^ 238000 * 2 := by
    have h : (128 : ℝ) ≤ z := by exact_mod_cast hz
    have he : gain x t * x ≤ gain x t * 2 ^ 238000 :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hx.2.2.1.le) (gain_pos x t).le
    linarith only [h,he,hx.2.2.2.2.2]
  have hc := hl.trans hu
  rw [gain, gain, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (by positivity)] at hc
  rw [show (238000 : ℕ) = 20000 + 218000 by decide, pow_add (2 : ℝ) 20000] at hc
  have he : (3 : ℝ) ^ oddCount y t ≤ 3 ^ oddCount x t * 2 ^ 20001 := by
    apply le_of_mul_le_mul_right _ (show 0 < (2 : ℝ) ^ 218000 by positivity)
    rw [show (20001 : ℕ) = 20000 + 1 by decide, pow_succ (2 : ℝ) 20000]
    convert hc using 1
    ring
  by_contra! bad
  have h1 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) bad
  rw [pow_add] at h1
  have h2 : (2 : ℝ) ^ 20001 < 3 ^ 12620 := by
    exact_mod_cast (show (2 : ℕ) ^ 20001 < 3 ^ 12620 by decide +kernel)
  exact (not_lt_of_ge (h1.trans he)) (mul_lt_mul_of_pos_left h2 (by positivity))

theorem pin_time (hz : 128 ≤ z) (h : ∀ x ∈ S, Pinned z t x) :
    harm S ≤ 12620 * (rate z / z) := by
  let U := S.image (fun x => oddCount x t)
  have bound : U.card ≤ 12620 := by
    rcases U.eq_empty_or_nonempty with h0|hne
    · simp [h0]
    let m := U.min' hne
    obtain ⟨x,hx,he⟩ := mem_image.mp (show m ∈ U from min'_mem U hne)
    have hu : U ⊆ Ico m (m + 12620) := by
      intro i hi
      refine mem_Ico.mpr ⟨min'_le _ _ hi, ?_⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
      exact he ▸ count_span hz (h x hx) (h y hy)
    exact (card_le_card hu).trans (by simp)
  have hh (i : ℕ) (_ : i ∈ U) :
      harm (S.filter fun x => oddCount x t = i) ≤ rate z / z := by
    refine pin_one (t := t) (k := i) hz ?_
    intro x hx
    exact ⟨h x (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
  apply le_trans (harm_total _ (fun _ hx => mem_image_of_mem _ hx) hh)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound)
    (div_nonneg (rate_pos _).le (Nat.cast_nonneg _))

end CollatzLocal.Descent
end
