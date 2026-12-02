import AHVRPrimeReconstruction
import AHVRPrimeContinuation
import AHVRPrimeGrowth

/-! Uniform vertical-height reconstruction from a raw prime-counting bound
for one primitive Dirichlet character. All constants below may depend on the
character and on the compact height set. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology CompactlySupported

namespace AHVR

open PrimeReconstruction

/-- The weighted prime-power reconstruction of the completed Dirichlet zero
divisor, assuming only the raw character PNT estimate and the AHVR witness. -/
theorem zeroCountingMeasure_from_primePowers_of_characterPNT
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {ι : Type} {γ : ι → ℝ} (w : CharacterWitness χ ι γ)
    (h : RawCharacterEstimate χ) (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => primeStatistic χ X f) atTop (𝓝 (zeroStatistic χ f)) :=
  zeroCountingMeasure_from_primePowers_of_boundaryEstimate χ w
    (boundaryPrimeEstimate_of_characterPNT χ hp h) f

end AHVR
