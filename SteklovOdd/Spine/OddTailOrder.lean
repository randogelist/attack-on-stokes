import Spine.OddTail
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! A sufficient coefficient condition for an odd cosine wave to be
decreasing on the half-period. The first sine controls all higher sines. -/

namespace SteklovOdd

private theorem oddTail_sine_bound {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) Real.pi) (n : ℕ) :
    |Real.sin ((n : ℝ) * x)| ≤ (n : ℝ) * Real.sin x := by
  have hs := Real.sin_nonneg_of_mem_Icc hx
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, add_mul, one_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)).trans ih
    · rw [abs_mul, abs_of_nonneg hs]
      exact mul_le_of_le_one_left hs (Real.abs_cos_le_one _)

private noncomputable def oddWaveTermDeriv (v : ℕ → ℝ) (x : ℝ) (i : ℕ) : ℝ :=
  v i * (-Real.sin (((2 * i + 1 : ℕ) : ℝ) * x) * (((2 * i + 1 : ℕ) : ℝ) * 1))

private theorem oddWaveTermDeriv_le (v : ℕ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) Real.pi)
    (i : ℕ) :
    oddWaveTermDeriv v x i ≤
      (if i = 0 then 0 else ((2 * i + 1 : ℕ) : ℝ) ^ 2 * |v i|) * Real.sin x -
      (if i = 0 then v 0 * Real.sin x else 0) := by
  by_cases hi : i = 0
  · subst i
    simp [oddWaveTermDeriv]
  rw [if_neg hi, if_neg hi, sub_zero]
  have hm : (0 : ℝ) ≤ ((2 * i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  refine (le_abs_self _).trans ?_
  rw [oddWaveTermDeriv, mul_one, abs_mul, abs_mul, abs_neg, abs_of_nonneg hm]
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (oddTail_sine_bound hx (2 * i + 1)) hm) (abs_nonneg (v i))
  exact h.trans_eq (by ring)

theorem oddWave_antitone (v : ℕ → ℝ) {N : ℕ} (hN : 0 < N)
    (hv : (∑ i ∈ Finset.range N, if i = 0 then 0 else ((2 * i + 1 : ℕ) : ℝ) ^ 2 * |v i|) ≤
      v 0) : AntitoneOn (oddWave v N) (Set.Icc (0 : ℝ) Real.pi) := by
  have hd (x : ℝ) : HasDerivAt (oddWave v N) (∑ i ∈ Finset.range N, oddWaveTermDeriv v x i) x :=
    HasDerivAt.fun_sum (u := Finset.range N)
      (A := fun i y => v i * Real.cos (((2 * i + 1 : ℕ) : ℝ) * y))
      (A' := oddWaveTermDeriv v x)
      (fun i _ => (((hasDerivAt_id' x).const_mul ((2 * i + 1 : ℕ) : ℝ)).cos).const_mul (v i))
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun x => ∑ i ∈ Finset.range N, oddWaveTermDeriv v x i) (convex_Icc _ _)
    (continuous_oddWave v N).continuousOn (fun x _ => (hd x).hasDerivWithinAt) ?_
  intro x hx
  have hx' : x ∈ Set.Icc (0 : ℝ) Real.pi := interior_subset hx
  have h₀ : (∑ i ∈ Finset.range N, if i = 0 then v 0 * Real.sin x else 0) =
      v 0 * Real.sin x := by simp [hN]
  refine (Finset.sum_le_sum (s := Finset.range N)
    (fun i _ => oddWaveTermDeriv_le v hx' i)).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h₀]
  exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hv (Real.sin_nonneg_of_mem_Icc hx'))

end SteklovOdd
