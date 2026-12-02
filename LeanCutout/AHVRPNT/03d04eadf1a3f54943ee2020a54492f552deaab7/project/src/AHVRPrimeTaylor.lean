import AHVRPrimeTaylorWitness
import AHVRPrimeGerm

noncomputable section
open Filter Set
open scoped Topology CompactlySupported

namespace AHVR.PrimeReconstruction

theorem hasSum_taylorPrimeResponse {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (t : ℝ) {a : ℝ}
    (ha : 0 < a) (ha' : a < 3) :
    HasSum (taylorPrimeTerm χ a t) (characterResponse χ (chart a t)) :=
  hasSum_taylorPrimeResponse_of_nonvanishing χ hp t ha ha' (Character.completion_ne_zero_right χ)

theorem taylorPrimeResponse_eq {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (t : ℝ) {a : ℝ}
    (ha : 0 < a) (ha' : a < 3) :
    taylorPrimeResponse χ a t = characterResponse χ (chart a t) :=
  (hasSum_taylorPrimeResponse χ hp t ha ha').tsum_eq

end AHVR.PrimeReconstruction

namespace AHVR

open PrimeReconstruction

theorem principal_zeroCountingMeasure_from_taylorPrimePowers (f : C_c(ℝ, ℝ)) :
    Tendsto (fun X : ℕ => weightedStatistic
      (fun t => (taylorPrimeResponse (1 : DirichletCharacter ℂ 1) (width X) t).re) f)
      atTop (𝓝 (zeroStatistic (1 : DirichletCharacter ℂ 1) f)) :=
  zeroCountingMeasure_from_taylorPrimePowers_of_witness _
    DirichletCharacter.isPrimitive_one_level_one principal_character_ahvr f

end AHVR
