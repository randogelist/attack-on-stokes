import AHVRPrimeArithmetic
import AHVRPrimeCutoffRate
import AHVRPrimeEulerIdentity

noncomputable section

open Filter
open scoped Topology

namespace AHVR.PrimeReconstruction

theorem correctedResponse_tendsto_euler {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun X => completionCorrection χ s - correctedPrimeSum χ X s) atTop
      (𝓝 (characterResponse χ s)) := by
  have h := (tendsto_const_nhds (x := completionCorrection χ s)).sub
    (correctedPrimeSum_tendsto_right χ hs)
  rw [characterResponse_euler χ hp hs]
  convert h using 2 <;> ring

def exactResponse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) (t : ℝ) : ℝ :=
  (characterResponse χ (responsePoint X t)).re

/-- The quantitative arithmetic input. This bound is on the actual finite twisted
von Mangoldt sum, uniformly over compact sets of heights. The exponent 5 gives
(log X)^(5/2) * exp(-√log X). The constant may depend on the character and K. -/
def BoundaryPrimeEstimate {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ X : ℕ in atTop, ∀ t ∈ K,
      |approxResponse χ X t - exactResponse χ X t| ≤ C * primeTailRate 5 X

end AHVR.PrimeReconstruction
