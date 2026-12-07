import StrongMeasuremanGaussianDensity
import StrongMeasuremanGaussianSupport

/-! Full support and nondegeneracy of the fixed Gaussian in the original
smooth topology on periodic, mean-zero, solenoidal physical fields. -/

namespace StrongMeasureman.TorusGaussian
open MeasureTheory ProbabilityTheory Measureman Set

noncomputable section

local instance : MeasurableSpace (periodicSmoothData 3) := borel _
local instance : BorelSpace (periodicSmoothData 3) := ⟨rfl⟩

instance fieldLaw_isOpenPosMeasure : fieldLaw.IsOpenPosMeasure :=
  (isOpenPosMeasure_iff_dense_fourier_span synthesis measurable_synthesis
    ae_hasSum_synthesis).mpr dense_span_gaussianMode

theorem fieldLaw_support : fieldLaw.support = univ := Measure.support_eq_univ

/-- Each nonzero continuous real linear observation of the original field
has strictly positive variance. -/
theorem dualVariance_pos (L : periodicSmoothData 3 →L[ℝ] ℝ) (hL : L ≠ 0) :
    0 < ∑' j, squareVariance (dualWeight L j) := by
  by_contra! h
  have he := le_antisymm h zero_le
  have hevent : IsOpen {a : periodicSmoothData 3 | L a ≠ 0} :=
    isOpen_ne_fun L.continuous continuous_const
  have hnonempty : ({a : periodicSmoothData 3 | L a ≠ 0} : Set _).Nonempty := by
    obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hL
    exact ⟨x, hx⟩
  have hpos := hevent.measure_pos fieldLaw hnonempty
  have hz : (fieldLaw.map L) ({0}ᶜ : Set ℝ) = 0 := by
    rw [map_dual_fieldLaw, he, gaussianReal_zero_var]
    simp
  rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton (0 : ℝ)).compl] at hz
  exact (ne_of_gt hpos) hz

end
end StrongMeasureman.TorusGaussian
