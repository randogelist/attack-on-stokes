import AHVRPrimeMomentWitness
import AHVRCharacterZeroFree

noncomputable section
open scoped Topology

namespace AHVR.PrimeReconstruction

theorem hasSum_primeMomentResponse {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (t : ℝ) {a : ℝ} (ha : 0 < a) (ha' : a < 3) :
    HasSum (primeMomentTerm χ a t) (characterResponse χ (chart a t)) :=
  hasSum_primeMomentResponse_of_nonvanishing χ hp t ha ha' (Character.completion_ne_zero_right χ)

end AHVR.PrimeReconstruction
