import CInfSmall.Contracts
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum

/-!
# Zero-datum calibration of the actual physical root

This module proves the exact `GlobalConclusion` for the datum zero.
It has no `AnalyticEndpoints` premise. Leray--Hopf uniqueness follows
directly from the competitor's energy inequality and its L² membership.

Scope: the singleton datum class `{0}`. This does not establish the full
critical small-data ball. The intended imported contracts use smoothness
order `∞` (not the analytic order `⊤`). All zero-solution proofs are valid
at any smoothness order, so they do not depend on an analytic assumption.

Candidate for external native Lean 4.33.0; no local Lean execution.
-/

set_option autoImplicit false
set_option Elab.async true

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators ContDiff

noncomputable section
namespace CInfSmall.ZeroMilestone

theorem kineticEnergy_nonneg (f : Field) : 0 ≤ kineticEnergy f := by
  exact integral_nonneg (fun x => sq_nonneg ‖f x‖)

theorem gradientEnergy_nonneg (J : GradientField) : 0 ≤ gradientEnergy J := by
  apply integral_nonneg
  intro x
  exact Finset.sum_nonneg (fun j _ =>
    Finset.sum_nonneg (fun i _ => sq_nonneg (J x j i)))

@[simp] theorem kineticEnergy_zero : kineticEnergy (0 : Field) = 0 := by
  simp [kineticEnergy]

/-- The L² premise prevents a totalized nonintegrable integral from being
mistaken for a zero norm. -/
theorem ae_zero_of_kineticEnergy_zero (f : Field)
    (hf : MemLp f 2 torusMeasure) (hzero : kineticEnergy f = 0) :
    f =ᵐ[torusMeasure] 0 := by
  have hint : Integrable (fun x => ‖f x‖ ^ 2) torusMeasure :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hsq : (fun x => ‖f x‖ ^ 2) =ᵐ[torusMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x‖) hint).mp hzero
  exact hsq.mono (fun x hx => by
    change f x = 0
    apply norm_eq_zero.mp
    have hx' : ‖f x‖ ^ 2 = 0 := hx
    exact sq_eq_zero_iff.mp hx')

/-- Every time slice, including both endpoints, is zero a.e. -/
theorem lerayHopf_zero_every_time {ν T : ℝ} {U : Velocity}
    (hν : 0 ≤ ν) (hU : LerayHopf ν (0 : Field) T U)
    {t : ℝ} (ht : t ∈ Icc 0 T) : U t =ᵐ[torusMeasure] 0 := by
  rcases hU with
    ⟨J, _, _, hLp, _, _, _, _, _, _, _, hEnergy, _⟩
  have hD : 0 ≤ ∫ s in Icc 0 t, gradientEnergy (J s) :=
    integral_nonneg (fun s => gradientEnergy_nonneg (J s))
  have hvisc : 0 ≤ 2 * ν * (∫ s in Icc 0 t, gradientEnergy (J s)) :=
    mul_nonneg (mul_nonneg zero_le_two hν) hD
  have hbound :
      kineticEnergy (U t) +
        2 * ν * (∫ s in Icc 0 t, gradientEnergy (J s)) ≤ 0 := by
    simpa only [kineticEnergy_zero] using hEnergy t ht
  have hle : kineticEnergy (U t) ≤ 0 :=
    (le_add_of_nonneg_right hvisc).trans hbound
  exact ae_zero_of_kineticEnergy_zero (U t) (hLp t ht)
    (le_antisymm hle (kineticEnergy_nonneg (U t)))

theorem zero_lhUnique {ν : ℝ} (hν : 0 ≤ ν) :
    LHUnique ν (0 : Field) (0 : Velocity) := by
  intro T hT U hU t ht
  exact lerayHopf_zero_every_time hν hU ht

@[simp] theorem fourierCoeff_zero (k : Frequency) (i : Fin 3) :
    fourierCoeff (0 : Field) k i = 0 := by
  simp [fourierCoeff, UnitAddTorus.mFourierCoeff]

@[simp] theorem sobolevTerm_zero (s : ℝ) (k : Frequency) :
    sobolevTerm s (0 : Field) k = 0 := by
  simp [sobolevTerm]

@[simp] theorem hNorm_zero (s : ℝ) : hNorm s (0 : Field) = 0 := by
  simp [hNorm]

@[simp] theorem criticalNorm_zero : criticalNorm (0 : Field) = 0 := by
  simp [criticalNorm]

theorem zero_hasSobolevNorm (s : ℝ) : HasSobolevNorm s (0 : Field) := by
  refine ⟨MemLp.zero, ?_⟩
  have hz : sobolevTerm s (0 : Field) = (fun _ : Frequency => (0 : ℝ)) := by
    funext k
    exact sobolevTerm_zero s k
  rw [hz]
  exact summable_zero

theorem zero_smoothDatum : SmoothDatum (0 : Field) := by
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ _ (fun _ : Vec => (0 : Vec))
    exact contDiff_const
  · simp [MeanZero]
  · intro x
    simp [divergence, spatialPartial]

theorem zero_smallDatum {ν C3 : ℝ} (hν : 0 < ν) (hC3 : 0 < C3) :
    SmallDatum ν C3 (0 : Field) := by
  refine ⟨zero_smoothDatum, ?_⟩
  rw [criticalNorm_zero]
  exact div_pos hν (mul_pos (by norm_num) (pow_pos hC3 3))

theorem zero_nseAt (ν t : ℝ) :
    NSEAt ν (0 : Velocity) (0 : Pressure) t := by
  intro x i
  simp [timeDerivative, convectionComponent, laplacianComponent, spatialPartial]

theorem zero_classicalOn (ν T : ℝ) (hT : 0 < T) :
    ClassicalOn ν (0 : Field) (0 : Velocity) (0 : Pressure) T := by
  refine ⟨hT, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · change ContDiffOn ℝ _ (fun _ : ℝ × Vec => (0 : Vec)) _
    exact contDiff_const.contDiffOn
  · change ContDiffOn ℝ _ (fun _ : ℝ × Vec => (0 : ℝ)) _
    exact contDiff_const.contDiffOn
  · intro t ht
    exact zero_nseAt ν t
  · intro t ht x
    simp [divergence, spatialPartial]
  · intro t ht
    simp [MeanZero]
  · intro t ht
    simp

theorem zero_globalEvolution (ν : ℝ) :
    GlobalEvolution ν (0 : Field) (0 : Velocity) (0 : Pressure) := by
  intro T hT
  exact zero_classicalOn ν T hT

theorem zero_strongSobolevTrace :
    StrongSobolevTrace (0 : Velocity) (0 : Field) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro m t ht
    exact zero_hasSobolevNorm (m : ℝ)
  · intro m s hs
    simpa only [Pi.zero_apply, sub_self, hNorm_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ))
        (nhdsWithin s (Ici 0)) (𝓝 0))

/-- Actual global smooth evolution and unrestricted LH uniqueness for zero.
No analytic endpoint package is an argument of this theorem. -/
theorem ZERO_DATUM_GLOBAL_REGULARITY {ν : ℝ} (hν : 0 < ν) :
    GlobalConclusion ν (0 : Field) :=
  ⟨0, 0, zero_globalEvolution ν, zero_strongSobolevTrace, zero_lhUnique hν.le⟩

/-- A concrete nonempty actual smooth solenoidal mean-zero regularity class.
The quantified datum class here is exactly the singleton `{0}`. -/
theorem ZERO_CLASS_NONEMPTY {ν : ℝ} (hν : 0 < ν) :
    ∃ u0 : Field, u0 = 0 ∧ SmoothDatum u0 ∧ GlobalConclusion ν u0 :=
  ⟨0, rfl, zero_smoothDatum, ZERO_DATUM_GLOBAL_REGULARITY hν⟩

theorem ZERO_SMALL_DATUM_CALIBRATION {ν C3 : ℝ}
    (hν : 0 < ν) (hC3 : 0 < C3) :
    ∃ u0 : Field, u0 = 0 ∧ SmallDatum ν C3 u0 ∧ GlobalConclusion ν u0 :=
  ⟨0, rfl, zero_smallDatum hν hC3, ZERO_DATUM_GLOBAL_REGULARITY hν⟩

end CInfSmall.ZeroMilestone
end
