-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Pin
public import R7Descent.Paths.Landing
public import R7Descent.Paths.Shade

/-! Acquiring a small weighted mass at one scale from the finite counting estimate. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens
open scoped Classical

variable {x a B M n j k H : ℕ}

private theorem clipped {r s g L : ℝ} (hr : 0 ≤ r) (hs : s ≤ 1) (hL : 0 < L)
    (hx : a ≤ x) (ha : 0 < a) :
    r * (s / x) ≤ (|r - g| + g ^ 2 / L) / a + L * (1 / x) := by
  have xp : (0 : ℝ) < x := by exact_mod_cast ha.trans_le hx
  have q : g ≤ g ^ 2 / L + L := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hL]
    linarith only [sq_nonneg (g - L), sq_nonneg g, sq_nonneg L]
  rw [← mul_div_assoc, mul_one_div]
  calc
    _ ≤ (|r - g| + g ^ 2 / L + L) / x := by
      exact div_le_div_of_nonneg_right
        ((mul_le_of_le_one_right hr hs).trans (by linarith only [q, le_abs_self (r - g)])) xp.le
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add_left (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (Nat.cast_le.mpr hx)) _

private theorem clip_sum (hn : 1 ≤ n) (ha : 0 < a) (hd : 3 ^ n ∣ a) (B M : ℕ) :
    ∑ x ∈ Ico a (2 * a), weight B M n x ≤ 64 / (n : ℝ) ^ 2 + 15 / n +
      (n : ℝ) ^ 3 * harm ((Ico a (2 * a)).filter (Flag B M)) := by
  obtain ⟨g, h1, h2⟩ := approximation hn
  let f := fun y => |refDensity n y - g y|
  let u := fun y => g y ^ 2
  let S := Ico a (2 * a)
  have period (v : ResidueGroup n → ℝ) : ∑ x ∈ S, v x = a * residueAvg n v := by
    rw [period_span n v (by omega : a ≤ 2 * a) hd (dvd_mul_of_dvd_right hd 2)]
    push_cast
    ring
  have h : (∑ x ∈ S, weight B M n x) ≤
      ∑ x ∈ S, ((f x + u x / (n : ℝ) ^ 3) / a +
        if Flag B M x then (n : ℝ) ^ 3 * (1 / x) else 0) := by
    refine sum_le_sum fun x hx => ?_
    by_cases he : Flag B M x
    · rw [ite_eq_left he]
      exact clipped (rho_nn n x) (shade_le B M x) (by positivity) (mem_Ico.mp hx).1 ha
    rw [ite_eq_right he, weight, shade_off he, zero_div, mul_zero]
    unfold f u
    positivity
  refine h.trans ?_
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, ← sum_div, period f, period u,
    ← sum_filter, ← mul_sum]
  apply add_le_add_left
  change (a * residueAvg n (fun y => |refDensity n y - g y|) +
    a * residueAvg n (fun y => g y ^ 2) / (n : ℝ) ^ 3) / (a : ℝ) ≤ _
  rw [mul_div_assoc, ← mul_add, mul_div_cancel_left₀ _ (by positivity)]
  refine add_le_add h1 ?_
  exact (div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ n ^ 3)).trans_eq
    (by field_simp)

theorem base_interval (hj : 1 ≤ j) (hk : k = 2 ^ j) (big : 2 ^ 40 ≤ k)
    (hn : n = k ^ 2) (ha : 0 < a) (hd : 3 ^ n ∣ a) (hu : 2 * a ≤ 2 ^ (4 * n)) :
    ∑ x ∈ Ico a (2 * a), weight (2 ^ (312 * j)) k n x ≤ 80 / (n : ℝ) := by
  have k1 : 0 < k := by omega
  have n1 : 0 < n := by rw [hn]; positivity
  let S := (Ico a (2 * a)).filter (Flag (2 ^ (312 * j)) k)
  have hs : harm S ≤ 2 ^ 29 * ((4 * n : ℕ) : ℝ) ^ 2 / ((2 : ℝ) ^ j) ^ 13 := by
    rw [hn]
    refine flags_small hj k1 ?_
    intro x hx
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    exact ⟨(mem_Ico.mp hx).2.trans_le (by rw [← hn]; exact hu), h⟩
  refine (clip_sum n1 ha hd _ _).trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hs (by positivity)) _).trans ?_
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have h2 : 64 / (n : ℝ) ^ 2 ≤ 64 / (n : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  refine (add_le_add (add_le_add_left h2 _) (show _ ≤ 1 / (n : ℝ) from ?_)).trans_eq ?_
  · have hpow : (2 : ℝ) ^ j = k := by exact_mod_cast hk.symm
    rw [hpow, hn]
    push_cast
    have hb : (2 : ℝ) ^ 40 ≤ k := by exact_mod_cast big
    field_simp
    linarith only [hb]
  · ring

end CollatzLocal.Power
end
