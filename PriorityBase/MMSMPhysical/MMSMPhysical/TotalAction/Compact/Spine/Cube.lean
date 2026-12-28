import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import MMSMPhysical.TotalAction.Compact.Spine.Fixed

/-! BX47, (116). Bound the actual scaled angular measure by the
coordinate cube. Retaining radius zero also gives the zero-mode lemma. -/
noncomputable section
open Set MeasureTheory BTierLeanTreeMirror MMSMQuantumExclusion ModifiedNSE
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
namespace Fixed

/-- The angular ball has unscaled volume at most (2s)^d. The argument
works at s = 0 and also in dimension zero. -/
theorem continuum_volume_le (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    volume {x : Euclidean.Space d | |(continuum d).ω x| ≤ s} ≤
      ENNReal.ofReal ((2 * s) ^ d) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  let lo : Fin d → ℝ := fun _ => -s
  let hi : Fin d → ℝ := fun _ => s
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hsub : {x : Euclidean.Space d | |(continuum d).ω x| ≤ s} ⊆
      e ⁻¹' Icc lo hi := by
    intro x hx
    change |‖x‖| ≤ s at hx
    have hcoord (i : Fin d) : -s ≤ x i ∧ x i ≤ s := by
      have h := (PiLp.norm_apply_le x i).trans ((le_abs_self _).trans hx)
      rw [Real.norm_eq_abs] at h
      exact abs_le.mp h
    exact ⟨fun i => (hcoord i).1,fun i => (hcoord i).2⟩
  calc
    _ ≤ volume (e ⁻¹' Icc lo hi) := measure_mono hsub
    _ = volume (Icc lo hi) := he.measure_preimage_equiv (Icc lo hi)
    _ = ENNReal.ofReal ((2 * s) ^ d) := by
      rw [Real.volume_Icc_pi]
      simp only [lo,hi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        show s - -s = 2 * s by ring, ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * s)]

/-- Use the same inverse-volume factor as Euclidean.spectralMoment. -/
theorem continuum_ball_le (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    (continuum d).σ {x : Euclidean.Space d | |(continuum d).ω x| ≤ s} ≤
      ENNReal.ofReal ((s / Real.pi) ^ d) := by
  have hp := Real.pi_pos
  have hc : 0 ≤ Euclidean.inverseVolumeFactor d := by
    unfold Euclidean.inverseVolumeFactor
    positivity
  have he : (2 * Real.pi)⁻¹ * (2 * s) = s / Real.pi := by
    field_simp <;> ring
  change ENNReal.ofReal (Euclidean.inverseVolumeFactor d) *
      volume {x : Euclidean.Space d | |(continuum d).ω x| ≤ s} ≤ _
  refine (mul_le_mul_of_nonneg_left (continuum_volume_le d hs)
    (show 0 ≤ ENNReal.ofReal (Euclidean.inverseVolumeFactor d) from bot_le)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc,Euclidean.inverseVolumeFactor,← inv_pow,← mul_pow,he]

/-- The low-frequency packet omits zero and includes its outer boundary. -/
theorem continuum_cube (d : ℕ) {s : ℝ} (hs : 0 < s) :
    let S := {x : Euclidean.Space d | 0 < |(continuum d).ω x| ∧ |(continuum d).ω x| ≤ s}
    (continuum d).σ S < ⊤ ∧ FrequencyCube d s (((continuum d).σ S).toReal) := by
  let S := {x : Euclidean.Space d | 0 < |(continuum d).ω x| ∧ |(continuum d).ω x| ≤ s}
  have hsub : S ⊆ {x : Euclidean.Space d | |(continuum d).ω x| ≤ s} :=
    fun _ hx => hx.2
  have h : (continuum d).σ S ≤ ENNReal.ofReal ((s / Real.pi) ^ d) :=
    (measure_mono hsub).trans (continuum_ball_le d hs.le)
  refine ⟨h.trans_lt ENNReal.ofReal_lt_top,Or.inl ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The closed ball of radius zero is null in positive dimension.
This proof does not need a separate non-atomicity instance. -/
theorem continuum_pos (d : ℕ) (hd : 0 < d) :
    ∀ᵐ x ∂(continuum d).σ, 0 < |(continuum d).ω x| := by
  have h := continuum_ball_le d (s := 0) le_rfl
  rw [zero_div,zero_pow hd.ne',ENNReal.ofReal_zero] at h
  apply ae_iff.mpr
  refine le_antisymm ((measure_mono ?_).trans h) bot_le
  intro x hx
  exact not_lt.mp hx

theorem continuum_triangle (d : ℕ) (x y : Euclidean.Space d) :
    |(continuum d).ω (x + y)| ≤ |(continuum d).ω x| + |(continuum d).ω y| := by
  change |‖x + y‖| ≤ |‖x‖| + |‖y‖|
  rw [abs_of_nonneg (norm_nonneg (x + y)), abs_of_nonneg (norm_nonneg x),
    abs_of_nonneg (norm_nonneg y)]
  exact norm_add_le x y

theorem continuum_vector (d : ℕ) (x : Euclidean.Space d) :
    ‖(WithLp.toLp 2 (fun j => (((continuum d).κ x j) : ℂ)) : Components d)‖ =
      |(continuum d).ω x| := by
  change ‖(WithLp.toLp 2 (fun j => (x j : ℂ)) : Components d)‖ = |‖x‖|
  rw [abs_of_nonneg (norm_nonneg x)]
  simp only [EuclideanSpace.norm_eq, PiLp.toLp_apply, Complex.norm_real]

theorem continuum_translate (d : ℕ) (x : Euclidean.Space d) :
    MeasurePreserving (fun y => x + y) (continuum d).σ (continuum d).σ :=
  measurePreserving_add_left (ENNReal.ofReal (Euclidean.inverseVolumeFactor d) •
    (volume : Measure (Euclidean.Space d))) x

theorem continuum_sfinite (d : ℕ) : SFinite (continuum d).σ := by
  change SFinite ((Euclidean.inverseVolumeFactor d).toNNReal •
    (volume : Measure (Euclidean.Space d)))
  infer_instance

end Fixed
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
