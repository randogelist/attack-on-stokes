import New.Exchange.GridParameters

/-!
The base case and reindexing follow New/Exchange/GridParameters.lean
in the compact GRH proof by Levent Alpöge with Claude, copyright 2026
Anthropic, PBC. Apache 2.0. See the compact project's NOTICE and LICENSE.

Separate the arithmetic of one progression from the grid induction.
-/

namespace Data
open Fintype Function Finset BlockIndex

attribute [local grind] Bool rowParameter sum_range_zero sum_range_succ
attribute [local grind norm] ite_mul card_gridIndex
local grind_pattern w_add_gap_le => D.w a τ, D.w b τ

/-- Extending a progression by one increases its clipped count by at most
one. It increases by one below the lower cutoff and by zero above the upper. -/
private lemma clipIncrement (x n a lo hi : ℤ)
    (hn : 0 ≤ n) (hl : lo ≤ a - 2 * n) (hu : a ≤ hi) :
    let count (k y : ℤ) := max 0 (min k ((y - x) / 2))
    let diff := count (n + 1) (a + 1) - count n a
    (if x < lo then 1 else 0) ≤ diff ∧ diff ≤ (if x < hi then 1 else 0) := by
  dsimp only
  split_ifs <;> omega

set_option maxHeartbeats 0 in
lemma interlaceByCounts {P} (D : Data P) (τ : D.Φ) x :
    (#{j | x < -D.gridParam true 0 D.m D.m τ j} -
      #{i | x < D.gridParam false 0 D.m D.m τ i} : ℤ) ∈ Icc 0 1 := by
  let φ y : ℤ := ite (x < y) 1 0; let g n y := max 0 (min n ((y - x) / 2))
  have C A n : ∑ i ∈ range n, φ (A - 2 * i) = g n (A + 1) ∧ ∑ i ∈ range n, φ (-1 + -(A - 2 * i)) =
      g n (2 * n - A - 2) := by induction n <;> grind -funext
  apply (by grind : ∀ s, Icc (φ s) (φ (-1 + -s)) ⊆ _) (2 * D.rowParameter τ D.r)
  push_cast [card_filter]; show ∑ _, φ _ - ∑ _, φ _ ∈ _
  simp [reindex_equiv D.gridBlockEquiv.symm, gridParam, sum_prod_type,
    sum_fin_eq_sum_range, ↓← mem_range, sum_range_succ, -neg_sub, ← two_mul, C]
  rw [(by grind : D.r = D.k - 1 + D.m)]; induction D.m
  · simp +contextual [rowParameter, ↓← Nat.lt_sub_iff_add_lt, ← mem_range, mul_sub, -neg_sub,
      C]; grind
  rename_i m ih
  -- The new row and its predecessor bound the negative progression.
  -- Negating both row parameters and shifting by one bounds the positive one.
  let w : ℤ := 2 * D.w (m + 1) τ
  let q := 2 * D.rowParameter τ (D.k - 1 + m)
  let r := 2 * D.rowParameter τ (D.k - 1 + (m + 1))
  have negStep : φ r ≤ g (D.t + 1) (D.t - w + 1) - g D.t (D.t - w) ∧
      g (D.t + 1) (D.t - w + 1) - g D.t (D.t - w) ≤ φ q :=
    clipIncrement x D.t (D.t - w) r q (by omega) (by grind) (by grind)
  have posStep : φ (-1 + -q) ≤ g (D.t : ℤ) (w + D.t) - g ((D.t : ℤ) - 1) (w + D.t - 1) ∧
      g (D.t : ℤ) (w + D.t) - g ((D.t : ℤ) - 1) (w + D.t - 1) ≤ φ (-1 + -r) := by
    have ht := D.r_add_six_le_t
    simpa only [sub_add_cancel] using
      clipIncrement x ((D.t : ℤ) - 1) (w + D.t - 1) (-1 + -q) (-1 + -r)
        (by omega) (by grind) (by grind)
  -- The two inequalities suffice from here. Avoid splitting the four clips again.
  clear C
  clear_value g
  clear_value φ
  grind -ring -funext (splits := 40)

end Data
