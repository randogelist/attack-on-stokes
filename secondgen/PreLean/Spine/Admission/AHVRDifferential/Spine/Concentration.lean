import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Concentration of positive logarithmic moments

The tilted mass on each fixed initial segment is exponentially small relative
to one positive atom with a larger tilt. No prime counting asymptotic enters.
-/

set_option autoImplicit false

namespace Secondgen.Admission.AHVRDifferential

open Filter
open scoped Topology

/-- Split the error into a uniform tail bound and a finite initial sum. -/
private theorem split_error {W : ℕ → ℝ} {f : ℕ → ℂ} {z : ℂ} {k : ℕ} {δ : ℝ}
    (hw : ∀ n, 0 ≤ W n) (hs : Summable W)
    (ht : Summable (fun n => (W n : ℂ) * f n))
    (hδ : 0 ≤ δ) (hf : ∀ n ≥ k, ‖f n - z‖ ≤ δ) :
    ‖(∑' n, (W n : ℂ) * f n) - ((∑' n, W n : ℝ) : ℂ) * z‖ ≤
      δ * (∑' n, W n) + ∑ n ∈ Finset.range k, W n * ‖f n - z‖ := by
  have hW : HasSum (fun n => (W n : ℂ)) ((∑' n, W n : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr hs.hasSum
  have herr : HasSum (fun n => (W n : ℂ) * f n - (W n : ℂ) * z)
      ((∑' n, (W n : ℂ) * f n) - ((∑' n, W n : ℝ) : ℂ) * z) :=
    ht.hasSum.sub (hW.mul_right z)
  have hterm (n : ℕ) :
      ‖(W n : ℂ) * f n - (W n : ℂ) * z‖ = W n * ‖f n - z‖ := by
    rw [← mul_sub, norm_mul, Complex.norm_of_nonneg (hw n)]
  refine le_of_tendsto herr.tendsto_sum_nat.norm ?_
  filter_upwards [eventually_ge_atTop k] with L hL
  change ‖∑ n ∈ Finset.range L, ((W n : ℂ) * f n - (W n : ℂ) * z)‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  simp only [hterm]
  rw [← Finset.sum_sdiff (Finset.range_subset_range.mpr hL)]
  refine add_le_add ?_ le_rfl
  let S := Finset.range L \ Finset.range k
  calc
    (∑ n ∈ S, W n * ‖f n - z‖) ≤ ∑ n ∈ S, δ * W n := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hkn : k ≤ n := Nat.le_of_not_gt fun h =>
        (Finset.mem_sdiff.mp hn).2 (Finset.mem_range.mpr h)
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hf n hkn) (hw n)
    _ ≤ δ * (∑' n, W n) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum S (fun n _ => hw n)) hδ

/-- Normalized positive moments recover the limit of any convergent probe.
The tilt need only be unbounded on the positive support of the weight. -/
theorem ratio_limit (w u : ℕ → ℝ) (f : ℕ → ℂ) (z : ℂ)
    (hw : ∀ n, 0 ≤ w n) (hu : ∀ n, 0 ≤ u n)
    (hlarge : ∀ B : ℝ, ∃ n : ℕ, B < u n ∧ 0 < w n)
    (hs : ∀ N : ℕ, Summable (fun n => w n * (u n) ^ N))
    (ht : ∀ N : ℕ, Summable (fun n => ((w n * (u n) ^ N : ℝ) : ℂ) * f n))
    (hf : Tendsto f atTop (𝓝 z)) :
    Tendsto (fun N : ℕ => (∑' n, ((w n * (u n) ^ N : ℝ) : ℂ) * f n) /
      ((∑' n, w n * (u n) ^ N : ℝ) : ℂ)) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ := half_pos hε
  obtain ⟨k, hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hf (ε / 2) hδ)
  have htail (n : ℕ) (hn : k ≤ n) : ‖f n - z‖ ≤ ε / 2 := by
    rw [← dist_eq_norm]
    exact (hk n hn).le
  let B := ∑ n ∈ Finset.range k, u n
  let C := ∑ n ∈ Finset.range k, w n * ‖f n - z‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun n _ => hu n
  obtain ⟨m, hm, hwm⟩ := hlarge B
  have hum : 0 < u m := hB.trans_lt hm
  have hdecay : Tendsto (fun N : ℕ => C / w m * (B / u m) ^ N) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hB hum.le) ((div_lt_one hum).mpr hm)
    simpa only [mul_zero] using hpow.const_mul (C / w m)
  filter_upwards [hdecay.eventually (gt_mem_nhds hδ)] with N hN
  let W (n : ℕ) := w n * (u n) ^ N
  let D := ∑' n, W n
  have hW (n : ℕ) : 0 ≤ W n := mul_nonneg (hw n) (pow_nonneg (hu n) N)
  have hwmN : 0 < W m := mul_pos hwm (pow_pos hum N)
  have hdom : W m ≤ D := (hs N).le_tsum m (fun n _ => hW n)
  have hD : 0 < D := hwmN.trans_le hdom
  have hsmall : C * B ^ N < ε / 2 * W m := by
    change C / w m * (B / u m) ^ N < ε / 2 at hN
    rw [div_pow, div_mul_div_comm] at hN
    exact (div_lt_iff₀ hwmN).mp hN
  have hhead : (∑ n ∈ Finset.range k, W n * ‖f n - z‖) ≤ C * B ^ N := by
    unfold C
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    have hnB : u n ≤ B := Finset.single_le_sum (fun i _ => hu i) hn
    unfold W
    rw [mul_right_comm (w n) ((u n) ^ N)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hu n) hnB N)
      (mul_nonneg (hw n) (norm_nonneg _))
  have hfin := (hhead.trans_lt hsmall).trans_le (mul_le_mul_of_nonneg_left hdom hδ.le)
  change dist ((∑' n, (W n : ℂ) * f n) / (D : ℂ)) z < ε
  rw [dist_eq_norm, div_sub' (Complex.ofReal_ne_zero.mpr hD.ne'), norm_div,
    Complex.norm_of_nonneg hD.le, div_lt_iff₀ hD]
  calc
    _ ≤ ε / 2 * D + ∑ n ∈ Finset.range k, W n * ‖f n - z‖ :=
      split_error (W := W) (f := f) (z := z) (k := k) hW (hs N) (ht N) hδ.le htail
    _ < ε / 2 * D + ε / 2 * D := add_lt_add_of_le_of_lt le_rfl hfin
    _ = ε * D := by rw [← add_mul, add_halves]

end Secondgen.Admission.AHVRDifferential
