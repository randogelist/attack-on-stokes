-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Pull
public import R7Descent.Paths.Fault

/-! Control of every bounded test supported in a multiplicative interval. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime
open scoped Classical

variable {a B M n m P : ℕ} {g : ℕ → ℝ}

def Tested (a : ℕ) (g : ℕ → ℝ) : Prop :=
  (∀ x, |g x| ≤ 1) ∧ (∀ x, g x ≠ 0 → 2 * a ≤ x ∧ x < 9 * a)

theorem sum_abs_small {P c d : ℕ} {f e : ℕ → ℝ}
    (h : ∀ x, |f x| ≤ e x) (hs : ∀ x, f x ≠ 0 → c ≤ x ∧ x < d) :
    |∑ x ∈ range P, f x| ≤ ∑ x ∈ Ico c d, e x := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  let U := (range P).filter (fun x => f x ≠ 0)
  have he : (∑ x ∈ range P, |f x|) = ∑ x ∈ U, |f x| := by
    symm
    refine sum_subset (filter_subset _ _) fun x hx hx' => ?_
    rw [show f x = 0 by by_contra hn; exact hx' (mem_filter.mpr ⟨hx, hn⟩), abs_zero]
  rw [he]
  exact (sum_le_sum fun x _ => h x).trans (sum_le_sum_of_subset_of_nonneg
    (fun x hx => mem_Ico.mpr (hs x (mem_filter.mp hx).2)) fun x _ _ =>
      (abs_nonneg _).trans (h x))

theorem observe_shift (ha : 0 < a) (hb : B ≤ a) (hp : 3 * a ≤ P)
    (hd : 3 ^ (n + 1) ∣ a) (ht : Tested a g) (hk : 2 ^ 40 ≤ M) (hM : M ^ 2 ≤ n + 1) :
    |observe B M (n + 1) (6 * P) (g ∘ tmap) - observe B M (n + 1) (6 * P) g| ≤
      17 * (dist (Nat.le_succ n) + 1 / (a : ℝ)) + 2000 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  have tr (x : ℕ) (h : g (tmap x) ≠ 0) : a ≤ x ∧ x < 18 * a := by
    obtain ⟨l, u⟩ := ht.2 _ h
    have := twice_bounds x
    omega
  have upper (x : ℕ) (hx : 3 * P ≤ x) : g x = 0 := by
    by_contra hv
    have := ht.2 _ hv
    omega
  rw [pull upper B M n, observe, ← sum_sub_distrib]
  let e := fun x => (|rho (n + 1) x - rho n x| +
    rho (n + 1) x * (1 / (a : ℝ) + (if Fault M x then 1 else 0))) / a
  have he : ∀ x, 0 ≤ e x := by
    intro x
    unfold e
    have := rho_nn (n + 1) x
    split <;> positivity
  refine le_trans (b := ∑ x ∈ Ico a (18 * a), e x) (sum_abs_small ?_ ?_) ?_
  · intro x
    simp only [Function.comp_apply, ← sub_mul]
    by_cases hz : g (tmap x) = 0
    · rw [hz, mul_zero, abs_zero]
      exact he _
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ht.1 _)).trans
      (prior_bound ha (tr _ hz).1 hb M n)
  · intro x hx
    exact tr x (fun hz => hx (by simp [hz]))
  · have hu : a ≤ 18 * a := by omega
    have hu' := dvd_mul_of_dvd_right hd 18
    unfold e
    simp_rw [mul_add (rho (n + 1) _), mul_ite, mul_one, mul_zero]
    rw [← sum_div, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_filter,
      dist_sum (Nat.le_succ n) hu hd hu', rho_sum (n + 1) hu hd hu']
    have hc := fault_weight hk hM ha hd
    refine (div_le_div_of_nonneg_right (add_le_add_right (add_le_add_right hc _) _)
      (Nat.cast_nonneg a)).trans_eq ?_
    push_cast
    field_simp
    ring

theorem observe_prec (ha : 0 < a) (hd : 3 ^ n ∣ a) (le : m ≤ n)
    (ht : Tested a g) (B M P : ℕ) :
    |observe B M n P g - observe B M m P g| ≤ 8 * dist le := by
  rw [observe, observe, ← sum_sub_distrib]
  refine le_trans (b := ∑ x ∈ Ico a (9 * a), |rho n x - rho m x| / (a : ℝ))
    (sum_abs_small ?_ ?_) ?_
  · intro x
    by_cases hz : g x = 0
    · rw [hz, mul_zero, mul_zero, sub_zero, abs_zero]
      positivity
    have hx : a ≤ x := by have := ht.2 x hz; omega
    rw [← sub_mul, weight, weight, ← sub_mul, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (shade_nn ..) (Nat.cast_nonneg _))]
    have := shade_nn B M x
    refine (mul_le_of_le_one_right (by positivity) (ht.1 _)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div₀ (abs_nonneg _) (mul_le_of_le_one_right (abs_nonneg _) (shade_le ..))
      (by positivity) (Nat.cast_le.mpr hx)
  · intro x hx
    have he := ht.2 x (fun hz => hx (by simp [hz]))
    omega
  · rw [← sum_div, dist_sum le (by omega) hd (dvd_mul_of_dvd_right hd _)]
    push_cast
    apply le_of_eq
    field_simp
    ring

end CollatzLocal.Power
end
