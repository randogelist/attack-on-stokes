import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite weighted-prefix certificate

A weighted upper bound with a strict numerical gap forces an unweighted
prefix below a prescribed linear bound. The proof uses only finite
summation by parts and order inequalities.

The weights are nonnegative on `1..X` and decrease at consecutive indices.
Only `w 1 ≤ 1` is needed for their normalization. In particular, the usual
assumption that every weight on `1..X` is at most one suffices.

There is no prime-counting, asymptotic, or infinite-summation input in this
module. All coefficient and weight assumptions are explicit hypotheses.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Zeta3Native.WeightedPrefix

private theorem sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, f k) = ∑ k ∈ Finset.range n, f (k + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.add_comm]

/-- If every prefix from `N` through `X` is at least `c` times its length,
then decreasing normalized weights preserve the corresponding lower bound,
up to the finite initial-prefix loss `c * N`. -/
theorem weighted_sum_lower_of_prefix_lower
    (a w : ℕ → ℝ) {N X : ℕ} {c : ℝ}
    (hN : 1 ≤ N) (hNX : N ≤ X) (hc : 0 ≤ c)
    (ha : ∀ k ∈ Finset.Icc 1 X, 0 ≤ a k)
    (hw : ∀ k ∈ Finset.Icc 1 X, 0 ≤ w k)
    (hwdec : ∀ k : ℕ, 1 ≤ k → k < X → w (k + 1) ≤ w k)
    (hwone : w 1 ≤ 1)
    (hprefix : ∀ n ∈ Finset.Icc N X,
      c * (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, a k) :
    c * (∑ k ∈ Finset.Icc 1 X, w k) - c * (N : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 X, a k * w k := by
  have hX : 1 ≤ X := hN.trans hNX
  have hXm : X - 1 + 1 = X := Nat.sub_add_cancel hX
  have hD : 0 ≤ c * (N : ℝ) := mul_nonneg hc (Nat.cast_nonneg N)
  have hexcess (k : ℕ) :
      (∑ i ∈ Finset.range k, (a (i + 1) - c)) =
        (∑ i ∈ Finset.range k, a (i + 1)) - c * (k : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have hpartial (k : ℕ) (hk : k ≤ X) :
      -(c * (N : ℝ)) ≤ ∑ i ∈ Finset.range k, (a (i + 1) - c) := by
    rw [hexcess]
    by_cases hNk : N ≤ k
    · have hp := hprefix k (Finset.mem_Icc.mpr ⟨hNk, hk⟩)
      rw [sum_Icc_one_eq_sum_range] at hp
      linarith
    · have hkN : k ≤ N := by omega
      have hsum : 0 ≤ ∑ i ∈ Finset.range k, a (i + 1) := by
        apply Finset.sum_nonneg
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact ha (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hck : c * (k : ℝ) ≤ c * (N : ℝ) :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkN) hc
      linarith
  have hboundary :
      w X * (-(c * (N : ℝ))) ≤
        w X * (∑ i ∈ Finset.range X, (a (i + 1) - c)) :=
    mul_le_mul_of_nonneg_left (hpartial X le_rfl)
      (hw X (Finset.mem_Icc.mpr ⟨hX, le_rfl⟩))
  have hdifferences :
      (∑ i ∈ Finset.range (X - 1),
        (w ((i + 1) + 1) - w (i + 1)) *
          (∑ j ∈ Finset.range (i + 1), (a (j + 1) - c))) ≤
        ∑ i ∈ Finset.range (X - 1),
          (w ((i + 1) + 1) - w (i + 1)) * (-(c * (N : ℝ))) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hiX : i + 1 ≤ X := by omega
    have hwi : w ((i + 1) + 1) ≤ w (i + 1) :=
      hwdec (i + 1) (by omega) (by omega)
    exact mul_le_mul_of_nonpos_left (hpartial (i + 1) hiX) (sub_nonpos.mpr hwi)
  have htelescope :
      (∑ i ∈ Finset.range (X - 1),
        (w ((i + 1) + 1) - w (i + 1))) = w X - w 1 := by
    simpa only [hXm, Nat.zero_add] using
      (Finset.sum_range_sub (fun k : ℕ ↦ w (k + 1)) (X - 1))
  have hparts :
      (∑ i ∈ Finset.range X, w (i + 1) * (a (i + 1) - c)) =
        w X * (∑ i ∈ Finset.range X, (a (i + 1) - c)) -
          ∑ i ∈ Finset.range (X - 1),
            (w ((i + 1) + 1) - w (i + 1)) *
              (∑ j ∈ Finset.range (i + 1), (a (j + 1) - c)) := by
    simpa only [smul_eq_mul, hXm] using
      (Finset.sum_range_by_parts (fun k : ℕ ↦ w (k + 1))
        (fun k : ℕ ↦ a (k + 1) - c) X)
  have hweighted :
      -(c * (N : ℝ)) ≤
        ∑ i ∈ Finset.range X, w (i + 1) * (a (i + 1) - c) := by
    rw [hparts]
    calc
      -(c * (N : ℝ)) ≤ -(c * (N : ℝ)) * w 1 := by
        simpa only [mul_one] using
          (mul_le_mul_of_nonpos_left hwone (neg_nonpos.mpr hD))
      _ = w X * (-(c * (N : ℝ))) -
          ∑ i ∈ Finset.range (X - 1),
            (w ((i + 1) + 1) - w (i + 1)) * (-(c * (N : ℝ))) := by
        rw [← Finset.sum_mul, htelescope]
        ring
      _ ≤ _ := sub_le_sub hboundary hdifferences
  have hexpand :
      (∑ i ∈ Finset.range X, w (i + 1) * (a (i + 1) - c)) =
        (∑ i ∈ Finset.range X, a (i + 1) * w (i + 1)) -
          c * (∑ i ∈ Finset.range X, w (i + 1)) := by
    calc
      _ = ∑ i ∈ Finset.range X,
          (a (i + 1) * w (i + 1) - c * w (i + 1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand] at hweighted
  have hfinal :
      c * (∑ i ∈ Finset.range X, w (i + 1)) - c * (N : ℝ) ≤
        ∑ i ∈ Finset.range X, a (i + 1) * w (i + 1) := by
    linarith
  simpa only [sum_Icc_one_eq_sum_range] using hfinal

/-- A finite weighted upper certificate and a strict gap force a prefix in
`[N,X]` strictly below `c * n`. Neither `c > 1` nor an asymptotic hypothesis
is required: the displayed numerical gap is the complete extra input. -/
theorem exists_prefix_lt_of_weighted_upper
    (a w : ℕ → ℝ) {N X : ℕ} {c η E : ℝ}
    (hN : 1 ≤ N) (hNX : N ≤ X) (hc : 0 < c) (hη : 0 < η)
    (ha : ∀ k ∈ Finset.Icc 1 X, 0 ≤ a k)
    (hw : ∀ k ∈ Finset.Icc 1 X, 0 ≤ w k)
    (hwdec : ∀ k : ℕ, 1 ≤ k → k < X → w (k + 1) ≤ w k)
    (hwone : w 1 ≤ 1)
    (hupper : η * (∑ k ∈ Finset.Icc 1 X, a k * w k) ≤
      (∑ k ∈ Finset.Icc 1 X, w k) + E)
    (hgap : E + η * c * (N : ℝ) <
      (η * c - 1) * (∑ k ∈ Finset.Icc 1 X, w k)) :
    ∃ n ∈ Finset.Icc N X, (∑ k ∈ Finset.Icc 1 n, a k) < c * (n : ℝ) := by
  classical
  apply Classical.byContradiction
  intro hnone
  have hprefix : ∀ n ∈ Finset.Icc N X,
      c * (n : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, a k := by
    intro n hn
    exact le_of_not_gt (fun hlt ↦ hnone ⟨n, hn, hlt⟩)
  have hlower := weighted_sum_lower_of_prefix_lower a w hN hNX hc.le
    ha hw hwdec hwone hprefix
  have hscaled := mul_le_mul_of_nonneg_left hlower hη.le
  nlinarith only [hscaled, hupper, hgap]

end Zeta3Native.WeightedPrefix
