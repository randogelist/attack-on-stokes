import AHVRPrimeBoundary
import AHVRPrimeTruncatedImport

/-! Sharp-cutoff reconstruction from the arithmetic Hilbert vector resolvent.
The truncated explicit formula controls the remainder and the AHVR zero count
bounds the contribution of the critical-line zeros. -/

noncomputable section
open Filter
open scoped Topology CompactlySupported

namespace AHVR
open PrimeReconstruction

/-- AHVR Prime-Power Reconstruction Theorem for Dirichlet Zeros, at the
prescribed moving abscissa and with the sharp arithmetic cutoff. -/
theorem zeroCountingMeasure_from_primePowers (hAHVR : ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => primeStatistic χ X f) atTop (𝓝 (zeroStatistic χ f)) := by
  obtain ⟨ι, γ, w⟩ := hAHVR q χ hp
  exact zeroCountingMeasure_from_primePowers_of_characterPNT χ hp w
    (rawCharacterEstimate_of_importedFormula hAHVR χ hp) f

end AHVR
