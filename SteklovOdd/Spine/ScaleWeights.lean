import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The normalized odd sine coefficients of the negative derivative.
Multiplication by cos² moves one step in either direction or stays
at the same frequency. At frequency one, sin(−s) contributes −sin(s). -/

namespace SteklovOdd

open Filter

noncomputable def scaleCoeff : ℕ → ℕ → ℝ
  | 0, _ => 0
  | N + 1, 0 => (1 / 4) * (2 + scaleCoeff N 0 + scaleCoeff N 1)
  | N + 1, i + 1 => (1 / 4) * (scaleCoeff N i + 2 * scaleCoeff N (i + 1) +
      scaleCoeff N (i + 2))

theorem scaleCoeff_first (N : ℕ) :
    scaleCoeff (N + 1) 0 = (1 / 4) * (2 + scaleCoeff N 0 + scaleCoeff N 1) := by
  rw [scaleCoeff]

theorem scaleCoeff_next (N i : ℕ) :
    scaleCoeff (N + 1) (i + 1) = (1 / 4) * (scaleCoeff N i + 2 * scaleCoeff N (i + 1) +
      scaleCoeff N (i + 2)) := by
  rw [scaleCoeff]

theorem scaleCoeff_vanish {N i : ℕ} (hi : N ≤ i) : scaleCoeff N i = 0 := by
  induction N generalizing i with
  | zero => rw [scaleCoeff]
  | succ N ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [scaleCoeff, ih (i := i) (by omega), ih (i := i + 1) (by omega),
        ih (i := i + 2) (by omega)]
      norm_num

theorem scaleCoeff_bounds (N i : ℕ) : 0 ≤ scaleCoeff N i ∧ scaleCoeff N i ≤ 1 := by
  induction N generalizing i with
  | zero => rw [scaleCoeff]; exact ⟨le_rfl, zero_le_one⟩
  | succ N ih =>
    cases i with
    | zero =>
      rw [scaleCoeff]
      constructor <;> linarith only [(ih 0).1, (ih 0).2, (ih 1).1, (ih 1).2]
    | succ i =>
      rw [scaleCoeff]
      constructor
      · linarith only [(ih i).1, (ih (i + 1)).1, (ih (i + 2)).1]
      · linarith only [(ih i).2, (ih (i + 1)).2, (ih (i + 2)).2]

private theorem scaleCoeff_step (N i : ℕ) : scaleCoeff N i ≤ scaleCoeff (N + 1) i := by
  induction N generalizing i with
  | zero =>
    rw [scaleCoeff]
    exact (scaleCoeff_bounds 1 i).1
  | succ N ih =>
    cases i with
    | zero =>
      rw [scaleCoeff_first N, scaleCoeff_first (N + 1)]
      linarith only [ih 0, ih 1]
    | succ i =>
      rw [scaleCoeff_next N i, scaleCoeff_next (N + 1) i]
      linarith only [ih i, ih (i + 1), ih (i + 2)]

private theorem scaleCoeff_mono (i : ℕ) : Monotone (fun N => scaleCoeff N i) :=
  monotone_nat_of_le_succ fun N => scaleCoeff_step N i

private theorem scaleCoeff_exists_limit :
    ∃ L : ℕ → ℝ, (∀ i, 0 ≤ L i ∧ L i ≤ 1) ∧
      ∀ i k : ℕ, Tendsto (fun N => scaleCoeff (N + k) i) atTop (nhds (L i)) := by
  let L (i : ℕ) := sSup (Set.range fun N => scaleCoeff N i)
  have hb (i : ℕ) : BddAbove (Set.range fun N => scaleCoeff N i) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (scaleCoeff_bounds N i).2
  have hle (N i : ℕ) : scaleCoeff N i ≤ L i := le_csSup (hb i) ⟨N, rfl⟩
  refine ⟨L, ?_, ?_⟩
  · intro i
    refine ⟨(scaleCoeff_bounds 0 i).1.trans (hle 0 i), csSup_le (Set.range_nonempty _) ?_⟩
    rintro _ ⟨N, rfl⟩
    exact (scaleCoeff_bounds N i).2
  · intro i k
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro a ha
      obtain ⟨x, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) ha
      filter_upwards [eventually_ge_atTop N] with n hn
      exact hN.trans_le (scaleCoeff_mono i (show N ≤ n + k by omega))
    · intro b hb'
      exact Eventually.of_forall fun n => (hle (n + k) i).trans_lt hb'

/-- Every bounded fixed point has zero deficit. The recurrence makes the
deficit at index i equal to 2i+1 times the deficit at index zero. -/
theorem tendsto_scaleCoeff (i : ℕ) :
    Tendsto (fun N => scaleCoeff N i) atTop (nhds 1) := by
  obtain ⟨L, hL, ht⟩ := scaleCoeff_exists_limit
  have h (j : ℕ) : Tendsto (fun N => scaleCoeff N j) atTop (nhds (L j)) := ht j 0
  have h₀ : L 0 = (1 / 4) * (2 + L 0 + L 1) := by
    have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
    apply tendsto_nhds_unique (ht 0 1)
    simpa only [scaleCoeff] using ((htwo.add (h 0)).add (h 1)).const_mul (1 / 4 : ℝ)
  have hs (j : ℕ) : L (j + 1) = (1 / 4) * (L j + 2 * L (j + 1) + L (j + 2)) := by
    apply tendsto_nhds_unique (ht (j + 1) 1)
    simpa only [scaleCoeff] using
      (((h j).add ((h (j + 1)).const_mul 2)).add (h (j + 2))).const_mul (1 / 4 : ℝ)
  have hd (j : ℕ) : L (j + 1) = L j - 2 * (1 - L 0) := by
    induction j with
    | zero => linarith only [h₀]
    | succ j ih => linarith only [ih, hs j]
  have hf (j : ℕ) : L j = L 0 - (j : ℝ) * (2 * (1 - L 0)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hd j]
  have he : L 0 = 1 := by
    refine le_antisymm (hL 0).2 (le_of_not_gt ?_)
    intro hlt
    have hp := mul_pos zero_lt_two (sub_pos.mpr hlt)
    obtain ⟨j, hj⟩ := exists_nat_gt (L 0 / (2 * (1 - L 0)))
    linarith only [(div_lt_iff₀ hp).mp hj, hf j, (hL j).1]
  have hi : L i = 1 := by rw [hf i, he, sub_self, mul_zero, mul_zero, sub_zero]
  simpa only [hi] using h i

noncomputable def scaleWeight (N i : ℕ) : ℝ :=
  (2 / ((2 * i + 1 : ℕ) : ℝ)) * scaleCoeff N i

theorem scaleWeight_nonneg (N i : ℕ) : 0 ≤ scaleWeight N i :=
  mul_nonneg (div_nonneg zero_lt_two.le (Nat.cast_nonneg _)) (scaleCoeff_bounds N i).1

theorem scaleWeight_le (N i : ℕ) : scaleWeight N i ≤ 2 / ((2 * i + 1 : ℕ) : ℝ) := by
  unfold scaleWeight
  have h := mul_le_mul_of_nonneg_left (scaleCoeff_bounds N i).2
    (div_nonneg zero_lt_two.le (Nat.cast_nonneg (2 * i + 1)) : (0 : ℝ) ≤ _)
  rwa [mul_one] at h

theorem tendsto_scaleWeight (i : ℕ) :
    Tendsto (fun N => scaleWeight N i) atTop (nhds (2 / ((2 * i + 1 : ℕ) : ℝ))) := by
  simpa only [scaleWeight, mul_one] using
    (tendsto_scaleCoeff i).const_mul (2 / ((2 * i + 1 : ℕ) : ℝ))

end SteklovOdd
