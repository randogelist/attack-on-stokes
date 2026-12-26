import Spine.HalfFull
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Order.Basic

/-! Rational approximation of a finite prefix, extended by zero.
Neither the finite cosine series nor its cost sees the omitted entries. -/

namespace SteklovOdd

open Filter

noncomputable def finiteRatVec (N : ℕ) (u : Fin N → ℚ) (i : ℕ) : ℝ :=
  if h : i < N then (u ⟨i, h⟩ : ℝ) else 0

theorem finiteRatVec_limit (N : ℕ) (v : ℕ → ℝ) :
    ∃ a : ℕ → Fin N → ℚ, (∀ n i, a n i ≠ 0) ∧ Tendsto (fun n => finiteRatVec N (a n)) atTop
      (nhds (fun i => if i < N then v i else 0)) := by
  have hden (n : ℕ) : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos
  have happrox (n : ℕ) (i : Fin N) :
      ∃ q : ℚ, v i.val < (q : ℝ) ∧ (q : ℝ) < v i.val + 1 / ((n : ℝ) + 1) :=
    exists_rat_btwn (lt_add_of_pos_right _ (div_pos one_pos (hden n)))
  let a (n : ℕ) (i : Fin N) := Classical.choose (happrox n i)
  have ha (n : ℕ) (i : Fin N) :
      v i.val < (a n i : ℝ) ∧ (a n i : ℝ) < v i.val + 1 / ((n : ℝ) + 1) :=
    Classical.choose_spec (happrox n i)
  refine ⟨a, fun n i => (Classical.choose_spec (approx n i)).1, tendsto_pi_nhds.mpr ?_⟩
  intro i
  by_cases hi : i < N
  · simp only [finiteRatVec, dif_pos hi, if_pos hi]
    refine tendsto_order.mpr ⟨?_, ?_⟩
    · intro b hb
      exact Eventually.of_forall fun n => hb.trans (ha n ⟨i, hi⟩).1
    · intro b hb
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / (b - v i))
      filter_upwards [eventually_gt_atTop M] with n hn
      have hmn : 1 / (b - v i) < (n : ℝ) + 1 :=
        (hM.trans (Nat.cast_lt.mpr hn)).trans (lt_add_of_pos_right _ one_pos)
      have hd : 1 / ((n : ℝ) + 1) < b - v i := by
        rw [div_lt_iff₀ (hden n), mul_comm]
        exact (div_lt_iff₀ (sub_pos.mpr hb)).mp hmn
      refine (ha n ⟨i, hi⟩).2.trans ?_
      change v i + 1 / ((n : ℝ) + 1) < b
      linarith only [hd]
  · simp only [finiteRatVec, dif_neg hi, if_neg hi]
    exact tendsto_const_nhds

theorem halfSeries_truncate (N : ℕ) (v : ℕ → ℝ) :
    halfSeries (fun i => if i < N then v i else 0) N = halfSeries v N := by
  funext x
  unfold halfSeries
  refine Finset.sum_congr rfl ?_
  intro i hi
  simp only [if_pos (Finset.mem_range.mp hi)]

theorem halfCost_truncate (N : ℕ) (v : ℕ → ℝ) :
    halfCost (fun i => if i < N then v i else 0) N = halfCost v N := by
  unfold halfCost
  refine congrArg (fun z : ℝ => Real.pi / 2 * z) (Finset.sum_congr rfl ?_)
  intro i hi
  simp only [if_pos (Finset.mem_range.mp hi)]

end SteklovOdd
