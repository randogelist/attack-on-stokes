import OZDI_asym.FixedOdd.Moments
import OZDI_asym.FixedOdd.Cell
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Compare the logarithmic moment at 3 with its integral on consecutive unit cells. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Secondgen.Admission.FixedOdd

private theorem kernel_interval (n k : ℕ) {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) :
    IntervalIntegrable (kernel n k) volume u v :=
  ContinuousOn.intervalIntegrable_of_Icc huv
    ((kernel_continuous n k).mono (fun _ hx => hu.trans hx.1))

private theorem integrated_cell (n : ℕ) (hn : 20 ≤ n) (m : ℝ) (hm : 1 ≤ m) :
    (∫ t in m..(m + 1), kernel n 2 t) - 16 * (∫ t in m..(m + 1), kernel n 3 t)
      ≤ kernel n 2 (m + 1) ∧
    kernel n 2 m ≤
      (∫ t in m..(m + 1), kernel n 2 t) + 16 * (∫ t in m..(m + 1), kernel n 3 t) := by
  have hle : m ≤ m + 1 := by linarith
  have h₂ := kernel_interval n 2 hm hle
  have h₃ := (kernel_interval n 3 hm hle).const_mul (16 : ℝ)
  have hconst (x : ℝ) : (∫ _t in m..(m + 1), x) = x := by
    rw [intervalIntegral.integral_const, show m + 1 - m = 1 by linarith, one_smul]
  constructor
  · have h : (∫ t in m..(m + 1), kernel n 2 t - 16 * kernel n 3 t)
        ≤ (∫ _t in m..(m + 1), kernel n 2 (m + 1)) :=
      intervalIntegral.integral_mono_on hle (h₂.sub h₃) intervalIntegrable_const
        (fun t ht => (cell_bounds n hn m t hm ht.1 ht.2).2)
    rw [intervalIntegral.integral_sub h₂ h₃, intervalIntegral.integral_const_mul,
      hconst (kernel n 2 (m + 1))] at h
    exact h
  · have h : (∫ _t in m..(m + 1), kernel n 2 m)
        ≤ (∫ t in m..(m + 1), kernel n 2 t + 16 * kernel n 3 t) :=
      intervalIntegral.integral_mono_on hle intervalIntegrable_const (h₂.add h₃)
        (fun t ht => (cell_bounds n hn m t hm ht.1 ht.2).1)
    rw [intervalIntegral.integral_add h₂ h₃, intervalIntegral.integral_const_mul,
      hconst (kernel n 2 m)] at h
    exact h

private def area (n k N : ℕ) : ℝ :=
  ∫ t in (1 : ℝ)..((N : ℝ) + 1), kernel n k t

private def prefixSum (n N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, kernel n 2 ((j : ℝ) + 1)

private theorem area_step (n k N : ℕ) :
    area n k (N + 1) = area n k N +
      (∫ t in ((N : ℝ) + 1)..(((N : ℝ) + 1) + 1), kernel n k t) := by
  have hs : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have he : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) + 1 := by linarith
  unfold area
  rw [Nat.cast_add, Nat.cast_one]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (kernel_interval n k le_rfl hs) (kernel_interval n k hs he)).symm

private theorem prefix_step (n N : ℕ) :
    prefixSum n (N + 1) = prefixSum n N + kernel n 2 ((N : ℝ) + 1) := by
  unfold prefixSum
  rw [Finset.sum_range_succ]

-- The lower estimate uses right endpoints, hence one extra term. The first term is zero.
private theorem prefix_bounds (n : ℕ) (hn : 20 ≤ n) (N : ℕ) :
    area n 2 N - 16 * area n 3 N ≤ prefixSum n (N + 1) ∧
    prefixSum n N ≤ area n 2 N + 16 * area n 3 N := by
  induction N with
  | zero =>
    have hn' : n ≠ 0 := by omega
    simp [prefixSum, area, kernel, zero_pow hn']
  | succ N ih =>
    have hm : (1 : ℝ) ≤ (N : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg N)
    obtain ⟨hl, hu⟩ := integrated_cell n hn ((N : ℝ) + 1) hm
    constructor
    · rw [area_step n 2 N, area_step n 3 N, prefix_step n (N + 1), Nat.cast_add, Nat.cast_one]
      linarith only [ih.1, hl]
    · rw [area_step n 2 N, area_step n 3 N, prefix_step n N]
      linarith only [ih.2, hu]

/-- Two-sided estimate on the positive series representing the absolute derivative at 3. -/
theorem moment_sandwich (n : ℕ) (hn : 20 ≤ n) (x : ℝ)
    (hx : HasSum (fun j : ℕ => kernel n 2 ((j : ℝ) + 1)) x) :
    (n.factorial : ℝ) / 2 ^ (n + 1) - 16 * ((n.factorial : ℝ) / 3 ^ (n + 1)) ≤ x ∧
    x ≤ (n.factorial : ℝ) / 2 ^ (n + 1) + 16 * ((n.factorial : ℝ) / 3 ^ (n + 1)) := by
  have h₂ : Tendsto (area n 2) atTop (𝓝 ((n.factorial : ℝ) / 2 ^ (n + 1))) := by
    have h := moment_limit n 2 (by decide)
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at h
    exact h
  have h₃ : Tendsto (area n 3) atTop (𝓝 ((n.factorial : ℝ) / 3 ^ (n + 1))) := by
    have h := moment_limit n 3 (by decide)
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
    exact h
  have hc : Tendsto (fun _ : ℕ => (16 : ℝ)) atTop (𝓝 16) := tendsto_const_nhds
  have hs : Tendsto (prefixSum n) atTop (𝓝 x) := hx.tendsto_sum_nat
  constructor
  · exact le_of_tendsto_of_tendsto (h₂.sub (hc.mul h₃)) (hs.comp (tendsto_add_atTop_nat 1))
      (Eventually.of_forall fun N => (prefix_bounds n hn N).1)
  · exact le_of_tendsto_of_tendsto hs (h₂.add (hc.mul h₃))
      (Eventually.of_forall fun N => (prefix_bounds n hn N).2)

end Secondgen.Admission.FixedOdd

end
