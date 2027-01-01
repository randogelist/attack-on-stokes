-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Shift
public import R7Descent.Paths.Base

/-! The change in the signed count between two scales. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime

variable {a B M P n : ℕ}

noncomputable def step (a x : ℕ) : ℝ := if 3 * a ≤ x then 1 else 0
noncomputable def cross (a x : ℕ) : ℝ := step a x - step a (tmap x)
noncomputable def strip (a x : ℕ) : ℝ := step a x - step (3 * a) x

theorem step_diff (a b x y : ℕ) : |step a x - step b y| ≤ 1 := by
  unfold step
  split <;> split <;> norm_num

theorem test_cross (a : ℕ) : Tested a (cross a) := by
  refine ⟨fun x => step_diff .., ?_⟩
  intro x h
  have := twice_bounds x
  have l : 2 * tmap x ≤ 3 * x + 1 := by unfold tmap; split <;> omega
  unfold cross step at h
  split at h <;> split at h <;> first | exact False.elim (h (sub_self _)) | omega

theorem test_strip (a : ℕ) : Tested a (strip a) := by
  refine ⟨fun x => step_diff .., ?_⟩
  intro x h
  unfold strip step at h
  split at h <;> split at h <;> first | exact False.elim (h (sub_self _)) | omega

theorem cross_base (a B M n P : ℕ) :
    observe B M n P (cross a) ≤ ∑ x ∈ Ico (3 * a) (2 * (3 * a)), weight B M n x := by
  have h : observe B M n P (cross a) ≤
      ∑ x ∈ (range P).filter (fun x => x ∈ Ico (3 * a) (2 * (3 * a))), weight B M n x := by
    unfold observe
    rw [sum_filter]
    refine sum_le_sum fun x _ => ?_
    by_cases hz : x ∈ Ico (3 * a) (2 * (3 * a))
    · rw [ite_eq_left hz]
      exact mul_le_of_le_one_right (weight_nn ..) ((le_abs_self _).trans ((test_cross a).1 x))
    rw [ite_eq_right hz]
    apply mul_nonpos_of_nonneg_of_nonpos (weight_nn ..)
    have := twice_bounds x
    rw [mem_Ico] at hz
    unfold cross step
    split <;> split <;> first | (exfalso; omega) | norm_num
  exact h.trans (sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2)
    fun _ _ _ => weight_nn ..)

theorem shift_identity (B M n a P : ℕ) :
    observe B M n P (cross (3 * a)) - observe B M n P (cross a) =
      observe B M n P (strip a ∘ tmap) - observe B M n P (strip a) := by
  unfold observe
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  simp only [cross, strip, Function.comp_apply]
  ring

theorem depth_lower (hn : 2 ≤ n) : n ^ 2 ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih =>
    rw [pow_succ 3]
    nlinarith

theorem shift_bound (ha : 0 < a) (hb : B ≤ a) (hp : 3 * a ≤ P) (hn : 92000 ≤ n)
    (hd : 3 ^ n ∣ a) {g : ℕ → ℝ} (hg : Tested a g) (hk : 2 ^ 40 ≤ M) (hM : M ^ 2 ≤ n) :
    |observe B M n (6 * P) (g ∘ tmap) - observe B M n (6 * P) g| ≤
      1700000 / (n : ℝ) ^ 2 := by
  have hl : n ^ 2 ≤ a := (depth_lower (by omega)).trans (Nat.le_of_dvd ha hd)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hc := observe_shift ha hb hp hd hg hk hM
  have hu := distance_bound hn (Nat.le_succ n) (by omega)
  have ht : 1 / (a : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hl)
  refine hc.trans ?_
  simp only [div_eq_mul_inv] at hu ht ⊢
  linarith only [hu, ht, show 0 ≤ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ by positivity]

theorem lift_one (ha : 0 < a) (hb : B ≤ a) (hp : 3 * a ≤ P) (hn : 92000 ≤ n)
    (hd : 3 ^ (n + 1) ∣ a) (hk : 2 ^ 40 ≤ M) (hM : M ^ 2 ≤ n) :
    observe B M (n + 1) (6 * P) (cross (3 * a)) ≤ observe B M n (6 * P) (cross a) +
      (2500000 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have he := (le_abs_self _).trans
    (shift_bound ha hb hp (hn.trans (Nat.le_succ n)) hd (test_strip a) hk
      (hM.trans (Nat.le_succ n)))
  rw [← shift_identity] at he
  have hl := (le_abs_self _).trans (observe_prec ha hd (Nat.le_succ n) (test_cross a) B M (6 * P))
  have hi := distance_bound (hn.trans (Nat.le_succ n)) (Nat.le_succ n) (by omega)
  simp only [div_eq_mul_inv] at he hi ⊢
  linarith only [he, hl, hi, show 0 ≤ (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ by positivity]

end CollatzLocal.Power
end
