import MethbokeAddon.QuasiFeffermanA.H1Spectral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory FourierTransform
open scoped FourierTransform ENNReal

namespace Mejor.Fourierman

open MethbokeAddon.QuasiFeffermanA MethbokeAddon.QuasiFeffermanA.H1Spectral
open QFA.Endpoints.Agmon (ComplexL2)
open QFA.Endpoints.Representation QFA.LC001SpectralReduction

/-- The dimensional Fourier weight on a physical whole-space H¹ slice in
dimension three gives the actual enstrophy divided by the derivative
normalization factor. -/
theorem wholeSpaceThree_enstrophy_eq_fourier_lintegral (u : PhysicalH1) :
    ENNReal.ofReal (physicalH1Enstrophy u) =
      ENNReal.ofReal (4 * Real.pi ^ 2) *
        (∫⁻ ξ : Space,
          ENNReal.ofReal (‖ξ‖ ^ 2) *
            ENNReal.ofReal (‖(𝓕 (complexifyL2 (physicalH1Velocity u)) : ComplexL2) ξ‖ ^ 2)) := by
  let f : Space → ℝ := fun ξ =>
    ‖ξ‖ ^ 2 * ‖(𝓕 (complexifyL2 (physicalH1Velocity u)) : ComplexL2) ξ‖ ^ 2
  have hint : Integrable f volume := physicalH1_fourier_enstrophy_integrable u
  have hn : ∀ᵐ ξ ∂volume, 0 ≤ f ξ :=
    Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [physicalH1_enstrophy_eq_fourier, ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (4 * Real.pi ^ 2) * ENNReal.ofReal (∫ ξ, f ξ) = _
  rw [ofReal_integral_eq_lintegral_ofReal hint hn]
  congr 1
  apply lintegral_congr
  intro ξ
  exact ENNReal.ofReal_mul (sq_nonneg _)

end Mejor.Fourierman

#print axioms Mejor.Fourierman.wholeSpaceThree_enstrophy_eq_fourier_lintegral
