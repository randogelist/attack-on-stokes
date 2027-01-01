/- Adapted from Level.Descent.Density.Ranks by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.EdgeCost

/-! Two uniform octave estimates for the ends of the source interval. -/

@[expose] public section
namespace CollatzLocal.Descent

open Finset CollatzLocal.Rival CollatzLocal.Slide

variable {S : Finset ℕ} {n t : ℕ}

theorem left_rank (sub : S ⊆ octave n) (hn : n < 218000)
    (h : ∀ x ∈ S, ∃ i, oddCount x i = 87000 ∧ scale ≤ advance x i) :
    harm S ≤ 1 / 10 ^ 12 := by
  let d := n - 47520
  have hr := r_pos
  have hu := u_pos
  have hd : d ≤ n := Nat.sub_le _ _
  have test (x : ℕ) (hx : x ∈ S) :
      r ^ (d + 3520) ≤ (r ^ 2) ^ oddCount x d := by
    obtain ⟨i,hc,hl⟩ := h x hx
    have hi := low_test (mem_Ico.mp (sub hx)).2 hc hl
    have he := count_mono x (by unfold d; omega : i ≤ d)
    rw [← pow_mul]
    apply pow_le_pow_right₀ r_one
    unfold d at *
    omega
  apply le_trans (cover_moment S (by positivity) (by positivity) hd sub test)
  have he : (1 + r ^ 2) / 2 = r * u := by norm_num [r, u]
  rw [he, mul_pow, pow_add, mul_div_mul_left _ _ (by positivity : r ^ d ≠ 0),
    div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ u_one (hd.trans hn.le)) (by positivity)) left_price

private theorem high_power (hn : 238000 ≤ n) (ht : t ≤ n) :
    u ^ t * 10 ^ 14 * r ^ 234012 ≤ r ^ n := by
  have hr := r_pos
  have hu := u_pos
  calc
    _ ≤ u ^ n * 10 ^ 14 * r ^ 234012 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u_one ht) (by positivity))
        (by positivity)
    _ = u ^ 238000 * 10 ^ 14 * u ^ (n - 238000) * r ^ 234012 := by
      conv => lhs; rw [← Nat.add_sub_of_le hn, pow_add]
      rw [mul_right_comm (u ^ 238000) _ ((10 : ℝ) ^ 14)]
    _ ≤ r ^ 3988 * r ^ (n - 238000) * r ^ 234012 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul right_price
        (pow_le_pow_left₀ hu.le u_le_r _) (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega

theorem right_rank (sub : S ⊆ octave n) (hn : 238000 ≤ n)
    (h : ∀ x ∈ S, oddCount x t ≤ 117000 ∧ advance x t < scale) :
    harm S ≤ 1 / 10 ^ 14 := by
  let d := min t n
  have hr := r_pos
  have hu := u_pos
  have hd : d ≤ n := min_le_right _ _
  have test (x : ℕ) (hx : x ∈ S) :
      r ^ n / r ^ (d + 234012) ≤ (1 / r ^ 2) ^ oddCount x d := by
    have he := high_test (mem_Ico.mp (sub hx)).1 (h x hx).1 (h x hx).2
    rw [div_pow, one_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity),
      ← pow_add, one_mul]
    exact pow_le_pow_right₀ r_one he
  apply le_trans (cover_moment S (by positivity) (by positivity) hd sub test)
  have he : (1 + 1 / r ^ 2) / 2 = u / r := by norm_num [r, u]
  rw [he, div_pow, pow_add r d]
  have hle := high_power hn hd
  field_simp
  linarith only [hle]

end CollatzLocal.Descent
end
