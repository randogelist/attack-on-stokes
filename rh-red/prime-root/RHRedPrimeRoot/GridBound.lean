import New.Exchange.GridParameters

/-!
The coordinate formulas come from New/Exchange/GridParameters.lean in
the compact GRH proof by Levent Alpöge with Claude, copyright 2026
Anthropic, PBC. Apache 2.0. See the compact project's NOTICE and LICENSE.

Bound the unshifted entry in units of the final centre. The shift is at
most one in absolute value, independently of the kind of entry.
-/

namespace Data

private lemma shiftedGridBound {W B : ℕ} (z : Bool) (n : ℕ) {y : ℤ}
    (hw : 1 ≤ W) (hb : 10 * W ≤ B)
    (hy : -(8 * (W : ℤ)) ≤ y ∧ y ≤ 8 * (W : ℤ)) :
    |(bif z then y + 1 else ite (n % 2 = 1) (y - 1) y)| ≤ (B : ℤ) := by
  rw [abs_le]
  cases z
  · simp only [Bool.cond_false]
    split <;> omega
  · simp only [Bool.cond_true]
    omega

variable {j : ℕ} {P} (D : Data P) {z : Bool} {i : ℕ} (τ : D.Φ)

set_option maxHeartbeats 0 in
/-- A single final weight controls both block signs and every row. -/
lemma absByCentres : i ≤ D.m → j ≤ D.m → ∀ x,
    |D.gridParam z 0 i j τ x| ≤ ⌈20 * D.b⌉₊ := by
  have hb : 10 * D.w (2 * D.m) τ ≤ ⌈20 * D.b⌉₊ := by
    rify
    grind [Nat.le_ceil, w_le_two_mul_b]
  let W := D.w (2 * D.m) τ
  have ht := D.k_add_t_add_one_le_h₂
  have hw : D.h₂ ≤ W := by unfold W w; omega
  have mono (l : ℕ) (hl : l ≤ 2 * D.m) : D.w l τ ≤ W := by
    unfold W w
    gcongr <;> exact hl
  intro hi hj x
  have hz : z.toNat ≤ 1 := by cases z <;> decide
  dsimp only [gridParam]
  refine shiftedGridBound (W := W) z (j + i) (by omega) hb ?_
  generalize D.gridBlockEquiv x = X
  rcases X with (a | ⟨l, b⟩) | ⟨l, b⟩ <;> dsimp only [Sum.elim]
  · have hr := D.r_add
    have hm := D.k_le_r
    have ha := mono (a.val + 2 - D.k) (by omega)
    rw [rowParameter]
    split <;> omega
  · have hl := mono (l.val + 1) (by omega)
    omega
  · have hl := mono (l.val + 1 + 0) (by omega)
    omega

end Data
