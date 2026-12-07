import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact-reference defect radius on an amplitude segment

CE08 assigns the action `V` of an admitted trajectory a strict defect-ball
radius. These estimates turn an independently supplied action bound into a
uniform lower bound for that radius on the unit amplitude segment.
-/

namespace AttackOnStokes.Bridges.D1_TRANSFER

open MeasureTheory

/-- Physical observations on a planar solution slab. The three observables
are the squared L² norm, the squared gradient L² norm, and the homogeneous
half-derivative norm. The calibration identifies the observed action.
Integrability of its fourth-power density follows from dissipation. -/
structure PlanarSlabEnergy (ν T L V : ℝ) where
  kinetic : ℝ → ℝ
  gradientSq : ℝ → ℝ
  halfNorm : ℝ → ℝ
  calibration : V = ∫ s in Set.Icc 0 T, halfNorm s ^ 4
  energy : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), kinetic s ≤ L ^ 2
  gradient_nonneg : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), 0 ≤ gradientSq s
  interpolation : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
    halfNorm s ^ 4 ≤ kinetic s * gradientSq s
  action_measurable : AEStronglyMeasurable (fun s => halfNorm s ^ 4)
    (volume.restrict (Set.Icc 0 T))
  gradient_integrable : Integrable gradientSq (volume.restrict (Set.Icc 0 T))
  dissipation : (∫ s in Set.Icc 0 T, gradientSq s) ≤ L ^ 2 / (2 * ν)

/-- Integrating the planar interpolation inequality bounds the action by
the product of the uniform energy and the integrated dissipation. -/
theorem PlanarSlabEnergy.action_le {ν T L V : ℝ} (p : PlanarSlabEnergy ν T L V) :
    V ≤ L ^ 4 / (2 * ν) := by
  have dom : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T),
      p.halfNorm s ^ 4 ≤ L ^ 2 * p.gradientSq s := by
    filter_upwards [p.interpolation, p.energy, p.gradient_nonneg] with s hI hE hZ
    exact hI.trans (mul_le_mul_of_nonneg_right hE hZ)
  have gradient : Integrable p.gradientSq (volume.restrict (Set.Icc 0 T)) :=
    p.gradient_integrable
  have majorant : Integrable (fun s => L ^ 2 * p.gradientSq s)
      (volume.restrict (Set.Icc 0 T)) := gradient.const_mul _
  have action : Integrable (fun s => p.halfNorm s ^ 4) (volume.restrict (Set.Icc 0 T)) := by
    apply majorant.mono' p.action_measurable
    filter_upwards [dom] with s hs
    change ‖p.halfNorm s ^ 4‖ ≤ L ^ 2 * p.gradientSq s
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ p.halfNorm s ^ 4)]
    exact hs
  calc
    V = ∫ s in Set.Icc 0 T, p.halfNorm s ^ 4 := p.calibration
    _ ≤ ∫ s in Set.Icc 0 T, L ^ 2 * p.gradientSq s := integral_mono_ae action majorant dom
    _ = L ^ 2 * ∫ s in Set.Icc 0 T, p.gradientSq s := integral_const_mul _ _
    _ ≤ L ^ 2 * (L ^ 2 / (2 * ν)) := mul_le_mul_of_nonneg_left p.dissipation (sq_nonneg L)
    _ = L ^ 4 / (2 * ν) := by ring

/-- CE08 radius in the critical data norm when the reference has zero defect. -/
noncomputable def defectRadius (ν D V : ℝ) : ℝ :=
  ν / (4 * D) * Real.exp (-(108 * D ^ 4 / ν ^ 3) * V)

theorem defectRadius_pos {ν D : ℝ} (hν : 0 < ν) (hD : 0 < D) (V : ℝ) :
    0 < defectRadius ν D V := by
  unfold defectRadius
  exact mul_pos (div_pos hν (by positivity)) (Real.exp_pos _)

/-- An upper bound for the action yields a lower bound for the available radius. -/
theorem defectRadius_antitone {ν D : ℝ}
    (hν : 0 < ν) (hD : 0 < D) {V B : ℝ} (hV : V ≤ B) :
    defectRadius ν D B ≤ defectRadius ν D V := by
  unfold defectRadius
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hV (neg_nonpos.mpr (by positivity))

/-- In dimension two the energy-action estimate for the datum of amplitude
`t` has the form `V ≤ (t * L)^4 / (2 * ν)`, where `L` is the unscaled
datum's L² norm. Every admitted amplitude in the unit segment therefore has
the same positive lower bound for its exact-reference radius. -/
theorem two_dimensional_ray_radius {ν D V t L : ℝ} (hν : 0 < ν) (hD : 0 < D)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hL : 0 ≤ L)
    (hV : V ≤ (t * L) ^ 4 / (2 * ν)) :
    ν / (4 * D) * Real.exp (-(54 * D ^ 4 * L ^ 4 / ν ^ 4)) ≤
      defectRadius ν D V := by
  have hscale : t * L ≤ L := by
    simpa using mul_le_mul_of_nonneg_right ht.2 hL
  have hpow : (t * L) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (mul_nonneg ht.1 hL) hscale 4
  have haction : V ≤ L ^ 4 / (2 * ν) :=
    hV.trans (div_le_div_of_nonneg_right hpow (by positivity))
  have hexp : -(54 * D ^ 4 * L ^ 4 / ν ^ 4) =
      -(108 * D ^ 4 / ν ^ 3) * (L ^ 4 / (2 * ν)) := by
    field_simp [hν.ne']
    ring
  rw [hexp]
  exact defectRadius_antitone hν hD haction

end AttackOnStokes.Bridges.D1_TRANSFER
