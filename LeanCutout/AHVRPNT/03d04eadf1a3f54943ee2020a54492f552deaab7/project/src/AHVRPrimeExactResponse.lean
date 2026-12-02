import AHVRCharacterCompletion
import AHVRPrimeResponsePoint

noncomputable section

open Filter
open scoped Topology

namespace AHVR.PrimeReconstruction

def exactResponse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) (t : ℝ) : ℝ :=
  (characterResponse χ (responsePoint X t)).re

theorem exactResponse_measurable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ) :
    Measurable (exactResponse χ X) := by
  have hp := (responsePoint_continuous X).measurable
  have hd := Character.completion_differentiable χ
  exact Complex.continuous_re.measurable.comp
    ((hd.deriv.continuous.measurable.comp hp).div (hd.continuous.measurable.comp hp))

end AHVR.PrimeReconstruction
