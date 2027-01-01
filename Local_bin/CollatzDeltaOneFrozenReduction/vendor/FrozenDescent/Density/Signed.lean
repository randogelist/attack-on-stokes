/- Adapted from Level.Descent.Density.Signed by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Window
public import FrozenDescent.Density.Period

/-! A signed change at one fixed interval costs at most half the absolute mean. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset CollatzPosDens
open scoped Classical

variable {n m a b x : ℕ}

theorem ticket_nonneg (F : ℕ → Prop) (k y : ℕ) : 0 ≤ ticket F k y := by
  unfold ticket
  split
  · exact div_nonneg (rho_nn ..) (by positivity)
  · exact le_rfl

theorem ticket_harm (F : ℕ → Prop) (k y : ℕ) : ticket F k y ≤ rho k y / y := by
  unfold ticket
  split
  · exact le_rfl
  · exact div_nonneg (rho_nn ..) (by positivity)

theorem one_difference (F : ℕ → Prop) (n m : ℕ) (hx : a ≤ x) (ha : 0 < a) :
    ticket F n x - ticket F m x ≤
      (|rho n x - rho m x| + (rho n x - rho m x)) / (2 * a) := by
  have hp : 0 < (a : ℝ) := by positivity
  have hn := neg_le_abs (rho n x - rho m x)
  have he : 0 ≤ (|rho n x - rho m x| + (rho n x - rho m x)) /
      (2 * (a : ℝ)) := div_nonneg (by linarith) (by positivity)
  unfold ticket
  split
  · rw [← sub_div]
    rcases le_total (rho n x - rho m x) 0 with h|h
    · exact (div_nonpos_of_nonpos_of_nonneg h (by positivity)).trans he
    · exact (div_le_div_of_nonneg_left h hp (Nat.cast_le.mpr hx)).trans_eq (by
        rw [abs_of_nonneg h]
        ring)
  · rwa [sub_zero]

theorem signed_upper (F : ℕ → Prop) (h : m ≤ n) (ha : 0 < a) (hd : 3 ^ n ∣ a) :
    full F n a (2 * a) - full F m a (2 * a) ≤ dist h / 2 := by
  have hb : 3 ^ n ∣ 2 * a := dvd_mul_of_dvd_right hd _
  have hc : 3 ^ m ∣ a := (pow_dvd_pow 3 h).trans hd
  have he : 3 ^ m ∣ 2 * a := (pow_dvd_pow 3 h).trans hb
  have hh : a ≤ 2 * a := by omega
  have h₁ := sum_le_sum (s := Ico a (2 * a))
    (fun x hx => one_difference F n m (mem_Ico.mp hx).1 ha)
  rw [sum_sub_distrib, ← sum_div, sum_add_distrib, sum_sub_distrib, dist_sum h hh hd hb,
    rho_sum n hh hd hb, rho_sum m hh hc he, sub_self, add_zero] at h₁
  apply h₁.trans_eq
  push_cast
  have : (0 : ℝ) < a := by positivity
  field_simp
  <;> ring

theorem signed_lower (F : ℕ → Prop) (h : m ≤ n) (ha : 0 < a) (hd : 3 ^ n ∣ a) :
    full F m a (2 * a) - full F n a (2 * a) ≤ dist h / 2 := by
  have hb : 3 ^ n ∣ 2 * a := dvd_mul_of_dvd_right hd _
  have hc : 3 ^ m ∣ a := (pow_dvd_pow 3 h).trans hd
  have he : 3 ^ m ∣ 2 * a := (pow_dvd_pow 3 h).trans hb
  have hh : a ≤ 2 * a := by omega
  have h₁ := sum_le_sum (s := Ico a (2 * a))
    (fun x hx => one_difference F m n (mem_Ico.mp hx).1 ha)
  have heq (x : ℕ) := abs_sub_comm (rho m x) (rho n x)
  simp_rw [heq] at h₁
  rw [sum_sub_distrib, ← sum_div, sum_add_distrib, sum_sub_distrib, dist_sum h hh hd hb,
    rho_sum n hh hd hb, rho_sum m hh hc he, sub_self, add_zero] at h₁
  apply h₁.trans_eq
  push_cast
  have : (0 : ℝ) < a := by positivity
  field_simp
  <;> ring

end CollatzLocal.Descent
end
