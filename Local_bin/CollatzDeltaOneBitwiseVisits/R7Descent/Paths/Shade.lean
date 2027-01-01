-- Modified for the BitwiseVisits source package. The module path and internal
-- imports use R7Descent in place of Level.Descent. Declarations are unchanged.
module

public import R7Descent.Paths.Pin
public import R7Descent.Density.Law

/-! A stopped path test. Its value is invariant except at the first visit to a local obstruction. -/

@[expose] public section
namespace CollatzLocal.Power
open Finset CollatzLocal.Descent CollatzLocal.Rival CollatzLocal.Slide

open CollatzPosDens.Level.FixedTime
open scoped Classical

variable {x y B M D i : ℕ}

theorem Stays.before (hx : Stays B D x) (hi : i ≤ D) : Stays B i x :=
  fun t ht => hx t (ht.trans hi)

theorem Stays.after (hx : Stays B D x) (hi : i + M ≤ D) :
    Stays B M (advance x i) := by
  intro t ht
  rw [← Slide.add]
  exact hx _ (by omega)

theorem Stays.shift (h : B ≤ x) : Stays B (D + 1) x ↔ Stays B D (tmap x) := by
  constructor
  · intro p t ht
    change B ≤ tmap^[t] (tmap x)
    rw [← Function.iterate_succ_apply]
    exact p (t + 1) (by omega)
  · rintro p (_|t) ht
    · exact h
    change B ≤ tmap^[t + 1] x
    rw [Function.iterate_succ_apply]
    exact p t (by omega)

/-- A two-sided test for the count of odd terms in one segment of a trajectory. -/
def Balanced (r t c : ℕ) : Prop :=
  (r - 2) * t ≤ 2 * r * c ∧ 2 * r * c ≤ (r + 2) * t

def lengthAt (k x : ℕ) := Nat.log 2 x / Nat.sqrt k

def Fault (k x : ℕ) : Prop :=
  Above 27 43 (Nat.log 2 x) x ∨
  (2048 * k ^ 2 ≤ Nat.log 2 x ∧ ¬ Balanced (Nat.sqrt k) (lengthAt k x)
    (oddCount x (lengthAt k x)))

def Flag (B k x : ℕ) : Prop :=
  ∃ i, Stays B i x ∧ Fault k (advance x i)

theorem flag_shift (h : B ≤ x) {k : ℕ} (hx : ¬ Fault k x) :
    Flag B k (tmap x) ↔ Flag B k x := by
  constructor
  · rintro ⟨t, ht, hf⟩
    exact ⟨t + 1, (Stays.shift h).mpr ht, by
      change Fault k (tmap^[t + 1] x)
      rw [Function.iterate_succ_apply]
      exact hf⟩
  · rintro ⟨_|t, ht, hf⟩
    · exact (hx hf).elim
    refine ⟨t, (Stays.shift h).mp ht, ?_⟩
    unfold advance at hf ⊢
    rwa [Function.iterate_succ_apply] at hf

theorem state_growth (x t : ℕ) : advance x t ≤ 2 ^ t * x := by
  induction t with
  | zero => simp [advance]
  | succ t ih =>
    rw [Slide.add, pow_succ', mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 ih)
    change tmap (advance x t) ≤ 2 * advance x t
    unfold tmap
    split <;> omega

theorem flags_small {j k : ℕ} {S : Finset ℕ} (hj : 1 ≤ j) (hk : 0 < k)
    (h : ∀ x ∈ S, x < 2 ^ (4 * k ^ 2) ∧ Flag (2 ^ (312 * j)) k x) :
    harm S ≤ 2 ^ 29 * ((4 * k ^ 2 : ℕ) : ℝ) ^ 2 / ((2 : ℝ) ^ j) ^ 13 := by
  refine charge_tracks hj ?_
  intro x hx
  obtain ⟨hu, t, ht, he⟩ := h x hx
  by_cases hl : 256 * (4 * k ^ 2) ≤ t
  · exact terminal_cut hu (by positivity) (ht.before hl) hj
  refine finite_cut hu (by positivity) ht (Or.inr ?_) hj
  have hy : advance x t < 2 ^ (t + 4 * k ^ 2) := by
    rw [pow_add]
    exact (state_growth x t).trans_lt (Nat.mul_lt_mul_of_pos_left hu (by positivity))
  have hy0 := ht t le_rfl
  have hp : 0 < advance x t := lt_of_lt_of_le (by positivity) hy0
  have := Nat.log_lt_of_lt_pow hp.ne' hy
  exact he.resolve_right (fun e => by have := e.1; omega)

noncomputable def shade (B M x : ℕ) : ℝ := if Flag B M x then 1 else 0

theorem shade_nn (B M x : ℕ) : 0 ≤ shade B M x := by unfold shade; split <;> norm_num
theorem shade_le (B M x : ℕ) : shade B M x ≤ 1 := by unfold shade; split <;> norm_num

theorem shade_off (hx : ¬ Flag B M x) : shade B M x = 0 := ite_eq_right hx

theorem shade_move (h : B ≤ x) (M : ℕ) :
    |shade B M (tmap x) - shade B M x| ≤ if Fault M x then 1 else 0 := by
  by_cases hf : Fault M x
  · rw [ite_eq_left hf]
    unfold shade
    split <;> split <;> norm_num
  · simp only [shade, flag_shift h hf, ite_eq_right hf, sub_self, abs_zero, le_refl]

noncomputable def weight (B M n x : ℕ) : ℝ := rho n x * (shade B M x / x)

theorem weight_nn (B M n x : ℕ) : 0 ≤ weight B M n x :=
  mul_nonneg (rho_nn ..) (div_nonneg (shade_nn ..) (Nat.cast_nonneg _))

theorem weight_bound (B M n x : ℕ) : weight B M n x ≤ rho n x / x := by
  rw [weight, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (rho_nn ..) (shade_le ..))
    (Nat.cast_nonneg _)

theorem weight_on {n : ℕ} (hx : Flag B M x) :
    weight B M n x = rho n x / x := by
  rw [weight, shade, ite_eq_left hx, mul_one_div]

end CollatzLocal.Power
end
