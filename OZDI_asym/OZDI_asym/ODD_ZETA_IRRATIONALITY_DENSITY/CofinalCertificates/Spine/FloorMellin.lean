import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.UnitInterval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reciprocal fractional part in the real Euler domain

At positive t the floor of its reciprocal counts the intervals with
right endpoint 1/(n+1) containing t. Their weighted indicators give a
nonnegative series with an integrable sum on the unit interval.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Filter MeasureTheory Set

private def mellinStep (s : ℝ) (n : ℕ) : ℝ → ℝ :=
  (Iic (1 / ((n : ℝ) + 1))).indicator (fun t => t ^ (s - 1))

private theorem mellinStep_mem {t : ℝ} (ht : 0 < t) (n : ℕ) :
    t ∈ Iic (1 / ((n : ℝ) + 1)) ↔ n ∈ Finset.range ⌊t⁻¹⌋₊ := by
  rw [mem_Iic, Finset.mem_range]
  change t ≤ 1 / ((n : ℝ) + 1) ↔ n + 1 ≤ ⌊t⁻¹⌋₊
  rw [Nat.le_floor_iff (inv_nonneg.mpr ht.le), Nat.cast_add, Nat.cast_one,
    ← one_div t, le_div_iff₀ (by positivity : 0 < (n : ℝ) + 1),
    le_div_iff₀ ht, mul_comm t]

private theorem mellinStep_hasSum (s : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => mellinStep s n t) (t ^ (s - 2) - fractInv t * t ^ (s - 1)) := by
  have hp : t ^ (s - 2) = t⁻¹ * t ^ (s - 1) := by
    rw [show s - 2 = s - 1 - 1 by ring, Real.rpow_sub_one ht.ne' (s - 1),
      div_eq_mul_inv, mul_comm]
  have he : (∑ n ∈ Finset.range ⌊t⁻¹⌋₊, mellinStep s n t) =
      t ^ (s - 2) - fractInv t * t ^ (s - 1) := by
    calc
      _ = ∑ _n ∈ Finset.range ⌊t⁻¹⌋₊, t ^ (s - 1) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [mellinStep, Set.indicator_of_mem ((mellinStep_mem ht n).mpr hn)]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          natCast_floor_eq_intCast_floor (inv_nonneg.mpr ht.le), hp]
        unfold fractInv Int.fract
        ring
  rw [← he]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  rw [mellinStep, Set.indicator_of_notMem (mt (mellinStep_mem ht n).mp hn)]

private theorem mellinStep_integral {s : ℝ} (hs : 1 < s) (n : ℕ) :
    (∫ t in Ioc (0 : ℝ) 1, mellinStep s n t) = (1 / ((n : ℝ) + 1)) ^ s / s := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have ha : 1 / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos zero_lt_one hn).le, (div_le_one hn).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))⟩
  rw [← intervalIntegral.integral_of_le zero_le_one]
  change (∫ t in (0 : ℝ)..1,
    {x : ℝ | x ≤ 1 / ((n : ℝ) + 1)}.indicator (fun x => x ^ (s - 1)) t) = _
  rw [intervalIntegral.integral_indicator ha, integral_rpow (Or.inl (by linarith : -1 < s - 1)),
    sub_add_cancel, Real.zero_rpow (zero_lt_one.trans hs).ne', sub_zero]

private theorem mellinStep_integrals {s : ℝ} (hs : 1 < s)
    (hi : IntervalIntegrable (fun t => t ^ (s - 2) - fractInv t * t ^ (s - 1)) volume 0 1) :
    HasSum (fun n => ∫ t in Ioc (0 : ℝ) 1, mellinStep s n t)
      (∫ t in Ioc (0 : ℝ) 1, t ^ (s - 2) - fractInv t * t ^ (s - 1)) := by
  have hunit : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), t ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have ht : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      HasSum (fun n => mellinStep s n t) (t ^ (s - 2) - fractInv t * t ^ (s - 1)) := by
    filter_upwards [hunit] with t h
    exact mellinStep_hasSum s h.1
  refine MeasureTheory.hasSum_integral_of_dominated_convergence
    (F := mellinStep s) (f := fun t => t ^ (s - 2) - fractInv t * t ^ (s - 1))
    (mellinStep s) ?_ ?_ ?_ ?_ ht
  · intro n
    have hm : MeasurableSet (Iic (1 / ((n : ℝ) + 1))) := measurableSet_Iic
    exact ((Real.continuous_rpow_const (sub_nonneg.mpr hs.le)).measurable.indicator
      hm).aestronglyMeasurable
  · intro n
    filter_upwards [hunit] with t h
    have hn : 0 ≤ mellinStep s n t := by
      by_cases he : t ∈ Iic (1 / ((n : ℝ) + 1))
      · rw [mellinStep, Set.indicator_of_mem he]
        exact Real.rpow_nonneg h.1.le _
      · simp only [mellinStep, Set.indicator_of_notMem he, le_refl]
    exact (Real.norm_of_nonneg hn).le
  · filter_upwards [ht] with t h
    exact h.summable
  · have hb : Integrable (fun t => t ^ (s - 2) - fractInv t * t ^ (s - 1))
        (volume.restrict (Ioc (0 : ℝ) 1)) := hi.1
    refine hb.congr ?_
    filter_upwards [ht] with t h
    exact h.tsum_eq.symm

theorem fract_mellin {s : ℝ} (hs : 1 < s) :
    (∫ t in (0 : ℝ)..1, fractInv t * t ^ (s - 1)) =
      1 / (s - 1) - (∑' n : ℕ, (1 / ((n : ℝ) + 1)) ^ s) / s := by
  have hf : IntervalIntegrable fractInv volume 0 1 := by
    have hc : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    refine hc.mono_fun' fractInv_measurable.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, fractInv, abs_of_nonneg (Int.fract_nonneg t⁻¹)]
    exact (Int.fract_lt_one t⁻¹).le
  have hw : IntervalIntegrable (fun t => fractInv t * t ^ (s - 1)) volume 0 1 :=
    hf.mul_continuousOn (Real.continuous_rpow_const (sub_nonneg.mpr hs.le)).continuousOn
  have hr : -1 < s - 2 := by linarith
  have hp : IntervalIntegrable (fun t : ℝ => t ^ (s - 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have he := (mellinStep_integrals hs (hp.sub hw)).tsum_eq
  simp_rw [mellinStep_integral hs] at he
  rw [tsum_div_const, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub hp hw, integral_rpow (Or.inl hr),
    show s - 2 + 1 = s - 1 by ring, Real.one_rpow, Real.zero_rpow (sub_pos.mpr hs).ne',
    sub_zero] at he
  rw [he, sub_sub_cancel]

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
