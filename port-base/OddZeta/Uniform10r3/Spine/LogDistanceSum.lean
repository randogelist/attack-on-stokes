import OddZeta.Uniform10r3.Spine.LogDistanceStep

/-! Telescope the one-step inequalities from 1 through N. -/
noncomputable section
namespace UniformOddZeta.Distance

def logPart (N : ℕ) : ℝ :=
  2 * ∑ d ∈ Finset.range N, ((N : ℝ) - d) * Real.log d

theorem logPart_bound (N : ℕ) (hN : 1 ≤ N) :
    |logPart N - (N : ℝ)^2 * (Real.log N - 3/2)| ≤ 8 * N * (Real.log N + 1) := by
  let n := N - 1
  have hn : n + 1 = N := by unfold n; omega
  have hn' : (n : ℝ) = (N : ℝ) - 1 := by
    have hh : (n : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hn
    linarith only [hh]
  let F (i : ℕ) := primitive N ((i + 1 : ℕ) : ℝ)
  let G (i : ℕ) := Real.log ((i + 1 : ℕ) : ℝ)
  let T (i : ℕ) := ((N : ℝ) - i) * Real.log i
  let E (i : ℕ) := F (i+1) - F i - T (i+1)
  have hstep (i : ℕ) (hi : i ∈ Finset.range n) :
      -(Real.log N)/2 - 1/4 ≤ E i ∧ E i ≤ 2*(N : ℝ)*(G (i+1) - G i) := by
    have hi' := Finset.mem_range.mp hi
    have hx : (1 : ℝ) ≤ ((i+1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ i+1 by omega)
    have htop : ((i+1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast (show i + 1 + 1 ≤ N by omega)
    simpa only [E, F, G, T, Nat.cast_add, Nat.cast_one] using
      primitive_step (N : ℝ) ((i+1 : ℕ) : ℝ) hx htop
  have hT : logPart N = 2 * ∑ i ∈ Finset.range n, T (i+1) := by
    have h := Finset.sum_range_succ' T n
    rw [hn, show T 0 = 0 by simp [T], add_zero] at h
    change 2 * (∑ i ∈ Finset.range N, T i) = _
    rw [h]
  have hE : (∑ i ∈ Finset.range n, E i) =
      primitive N N - primitive N 1 - logPart N / 2 := by
    unfold E
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub F n, hT]
    simp only [F, hn, Nat.zero_add, Nat.cast_one]
    ring
  have hlo := Finset.sum_le_sum (s := Finset.range n) fun i hi => (hstep i hi).1
  have hhi := Finset.sum_le_sum (s := Finset.range n) fun i hi => (hstep i hi).2
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hn', hE] at hlo
  rw [hE, ← Finset.mul_sum, Finset.sum_range_sub G n] at hhi
  simp only [G, hn, Nat.zero_add, Nat.cast_one, Real.log_one, sub_zero] at hhi
  unfold primitive at hlo hhi
  rw [Real.log_one] at hlo hhi
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog := Real.log_nonneg hN'
  have hprod := mul_nonneg (Nat.cast_nonneg N) hlog
  exact abs_le.mpr ⟨by linarith only [hhi, hN', hprod],
    by linarith only [hlo, hN', hlog, hprod]⟩

end UniformOddZeta.Distance
