import Spine.CountableExcess
import Spine.HalfBox

/-! Rational witnesses for the excess estimate. Approximating both
parameters from above preserves nonnegativity of the threshold. -/

namespace SteklovOdd

open Set MeasureTheory

theorem continuous_excessCost {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    Continuous (fun z : ℝ × ℝ => excessCost f t z.1 z.2) := by
  let g (z : ℝ × ℝ) (x : ℝ) := max ((f x - z.1) ^ 2 - z.2) 0
  have hg : Continuous (Function.uncurry g) := by
    change Continuous (fun y : (ℝ × ℝ) × ℝ => max ((f y.2 - y.1.1) ^ 2 - y.1.2) 0)
    exact ((((hf.comp continuous_snd).sub (continuous_fst.comp continuous_fst)).pow 2).sub
      (continuous_snd.comp continuous_fst)).max continuous_const
  have hi : Continuous (fun z : ℝ × ℝ => ∫ x in (0 : ℝ)..Real.pi, g z x) := by
    have hc := continuous_parametric_integral_of_continuous (μ := volume)
      (s := Icc (0 : ℝ) Real.pi) (f := g) hg isCompact_Icc
    simpa only [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Icc_eq_integral_Ioc]
      using hc
  have hlin : Continuous (fun z : ℝ × ℝ => z.2 * (Real.pi * t)) :=
    continuous_snd.mul continuous_const
  exact hlin.add hi

theorem RationalExcessBound.countable (h : RationalExcessBound) : CountableExcessBound := by
  intro r hr N hn u _ _ ε hε
  let v := finiteRatVec N u
  obtain ⟨d, q, hq, he⟩ := h.all hr v hn
  have hc : ContinuousAt (fun z : ℝ × ℝ => excessCost (halfSeries v N) r z.1 z.2) (d, q) :=
    (continuous_excessCost (continuous_halfSeries v N) r).continuousAt
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc (ε : ℝ) (Rat.cast_pos.mpr hε)
  obtain ⟨d', hd₁, hd₂⟩ := exists_rat_btwn (lt_add_of_pos_right d hδ)
  obtain ⟨q', hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right q hδ)
  have hx : dist ((d' : ℝ), (q' : ℝ)) (d, q) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · change dist (d' : ℝ) d < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hd₁.le)]
      linarith only [hd₂]
    · change dist (q' : ℝ) q < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq₁.le)]
      linarith only [hq₂]
  have hh := hd hx
  rw [Real.dist_eq] at hh
  change |excessCost (halfSeries v N) r d' q' - excessCost (halfSeries v N) r d q| < (ε : ℝ) at hh
  refine ⟨d', q', Rat.cast_nonneg.mp (hq.trans hq₁.le), ?_⟩
  change excessCost (halfSeries v N) r d' q' ≤ oddCosRecip r * halfCost v N + ε
  linarith only [he, (abs_lt.mp hh).2]

end SteklovOdd
