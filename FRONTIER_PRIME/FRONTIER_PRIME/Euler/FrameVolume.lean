import FRONTIER_PRIME.Euler.IdealVolume
import FRONTIER_PRIME.Euler.ScaleVolume
import FRONTIER_PRIME.Euler.MixedFrame

/-! The discriminant covolume cancels the real determinant of the
archimedean normalization, including both factors at complex places. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory
open NumberField.Units.dirichletUnitTheorem
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

def fieldDelta : ℝ := Real.log |(NumberField.discr K : ℝ)|

theorem exp_fieldDelta : Real.exp (fieldDelta K / 2) = Real.sqrt |(NumberField.discr K : ℝ)| := by
  have hd : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  apply (sq_eq_sq₀ (Real.exp_pos _).le (Real.sqrt_nonneg _)).mp
  rw [sq, ← Real.exp_add, add_halves, fieldDelta, Real.exp_log hd, Real.sq_sqrt hd.le]

theorem classScale_pos (δ : ℝ) (C : ClassGroup (𝓞 K)) : 0 < classScale K δ C :=
  mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (inverseClassRep K C).property)))

theorem class_covolume (C : ClassGroup (𝓞 K)) :
    ZLattice.covolume (classLattice K C) =
      classScale K (fieldDelta K) C / (2 : ℝ) ^ nrComplexPlaces K := by
  rw [classLattice_covolume, classScale, exp_fieldDelta, inv_pow, div_eq_mul_inv]
  ring

theorem normalizedFrame_preserving (C : ClassGroup (𝓞 K)) (y : logSpace K) :
    MeasurePreserving (normalizedFrame K (fieldDelta K) C y) := by
  let c := classScale K (fieldDelta K) C
  let u := archChart K (0,y)
  have hc : 0 < c := classScale_pos K _ C
  have hu : placeWeight u = 0 := archChart_weight K (0,y)
  have hp : 0 < c / (2 : ℝ) ^ nrComplexPlaces K := by positivity
  have hi : Measure.map (idealEmbedding K C) volume =
      ENNReal.ofReal ((c / (2 : ℝ) ^ nrComplexPlaces K)⁻¹) • (volume : Measure (mixedSpace K)) := by
    rw [idealEmbedding_map_volume, ← classLattice_covolume, class_covolume] <;> rfl
  have hs : MeasurePreserving ((scaleMixed K u c) ∘ (idealEmbedding K C)) := by
    refine ⟨(scaleMixed K u c).continuous.measurable.comp
      (idealEmbedding K C).continuous.measurable, ?_⟩
    rw [← Measure.map_map (scaleMixed K u c).continuous.measurable
      (idealEmbedding K C).continuous.measurable, hi, Measure.map_smul,
      scaleMixed_volume K u hu hc, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_smul]
  exact (flatten_preserving K).comp hs

end
end FrontierPrime.Expanded.IdealOrbit
