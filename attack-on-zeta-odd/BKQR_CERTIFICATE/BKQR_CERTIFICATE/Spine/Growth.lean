import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two growth criteria are ordinary theorem arguments. This file is
independent of the sampling scheme and of any special value of zeta. -/

namespace BKQ.Certificate
noncomputable section

def U (h : ℕ → ℕ) (j : ℕ) : ℝ := (h j : ℝ) / 2 ^ j

/-- Subtraction-free form, also valid when the increment is negative. -/
def Growth (h : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, 16 ≤ j →
    j * (j + 1) * h (j + 1) ≤ j * (j + 1) * (2 * h j) + 7 * 2 ^ (j + 1)

def Dyadic (h : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 2 * U h (16 * 2 ^ (r + 1)) ≤ 1 + U h (16 * 2 ^ r)

def Saturates (h : ℕ → ℕ) : Prop :=
  ∃ J : ℕ, ∀ j : ℕ, J ≤ j → h j = 2 ^ j

theorem at_one {h : ℕ → ℕ} {j : ℕ} (hj : h j = 2 ^ j) : U h j = 1 := by
  unfold U
  rw [hj, Nat.cast_pow, Nat.cast_ofNat]
  exact div_self (by positivity)

theorem one_step {h : ℕ → ℕ} (grow : Growth h) (j : ℕ) (hj : 16 ≤ j) :
    U h (j + 1) + 7 / ((j : ℝ) + 1) ≤ U h j + 7 / (j : ℝ) := by
  have jp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have s : (j : ℝ) * ((j : ℝ) + 1) * (h (j + 1) : ℝ) ≤
      (j : ℝ) * ((j : ℝ) + 1) * (2 * (h j : ℝ)) + 7 * (2 : ℝ) ^ (j + 1) := by
    exact_mod_cast grow j hj
  have a : ((h (j+1) : ℝ) - 2 * (h j : ℝ)) / 2 ^ (j+1) ≤
      7 / ((j : ℝ) * ((j : ℝ) + 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [s]
  have b : U h (j+1) - U h j =
      ((h (j+1) : ℝ) - 2 * (h j : ℝ)) / 2 ^ (j+1) := by
    unfold U
    rw [pow_succ]
    field_simp <;> ring
  have c : 7 / ((j : ℝ) * ((j : ℝ) + 1)) =
      7 / (j : ℝ) - 7 / ((j : ℝ) + 1) := by
    field_simp <;> ring
  linarith only [a, b, c]

theorem budget {h : ℕ → ℕ} (grow : Growth h) {m n : ℕ}
    (hm : 16 ≤ m) (hmn : m ≤ n) :
    U h n + 7 / (n : ℝ) ≤ U h m + 7 / (m : ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
      have s := one_step grow n (hm.trans hn)
      rw [Nat.cast_succ]
      exact s.trans ih

theorem seed_lt {h : ℕ → ℕ} (hs : h 16 < 36864) :
    U h 16 + 7 / (16 : ℝ) < 1 := by
  have ht : (h 16 : ℝ) < 36864 := by exact_mod_cast hs
  unfold U
  norm_num
  linarith only [ht]

theorem growth_excludes_saturation {h : ℕ → ℕ}
    (seed : h 16 < 36864) (grow : Growth h) : ¬ Saturates h := by
  rintro ⟨J, hJ⟩
  let m := J + 16
  have hb := budget grow (m := 16) (n := m) le_rfl (by dsimp [m]; omega)
  have ha := at_one (h := h) (hJ m (by dsimp [m]; omega))
  have hn : (0 : ℝ) ≤ 7 / (m : ℝ) := by positivity
  push_cast at hb
  linarith only [hb, ha, hn, seed_lt seed]

theorem checkpoint_large (r : ℕ) : r < 16 * 2 ^ r := by
  induction r with
  | zero => norm_num
  | succ r ih =>
      rw [pow_succ, ← Nat.mul_assoc]
      omega

theorem dyadic_excludes_saturation {h : ℕ → ℕ}
    (seed : h 16 < 65536) (cx : Dyadic h) : ¬ Saturates h := by
  have below : ∀ r : ℕ, U h (16 * 2 ^ r) < 1 := by
    intro r
    induction r with
    | zero =>
        have ht : (h 16 : ℝ) < 65536 := by exact_mod_cast seed
        rw [pow_zero, mul_one]
        unfold U
        norm_num
        linarith only [ht]
    | succ r ih =>
        change U h (16 * 2 ^ (r + 1)) < 1
        linarith only [cx r, ih]
  rintro ⟨J, hJ⟩
  exact (ne_of_lt (below J)) (at_one (h := h) (hJ _ (checkpoint_large J).le))

theorem dyadic_of_growth {h : ℕ → ℕ} (seed : h 16 < 36864)
    (grow : Growth h) : Dyadic h := by
  intro r
  let j := 16 * 2 ^ r
  have hj : 16 ≤ j := by
    have := (show 0 < (2 : ℕ) ^ r by positivity)
    dsimp [j]
    omega
  have h2 : 16 * 2 ^ (r+1) = j * 2 := by rw [pow_succ, ← Nat.mul_assoc]
  rw [h2]
  change 2 * U h (j * 2) ≤ 1 + U h j
  have a := budget grow (m := 16) le_rfl hj
  have b := budget grow hj (show j ≤ j * 2 by omega)
  have c : 7 / ((j : ℝ) * 2) * 2 = 7 / (j : ℝ) := by
    have jp : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    field_simp <;> ring
  push_cast at a b
  linarith only [a,b,c,seed_lt seed]

end
end BKQ.Certificate
