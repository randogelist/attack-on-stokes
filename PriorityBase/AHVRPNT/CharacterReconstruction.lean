import AHVRPNTChecks.PriorityBase

open Filter AHVR.PrimeReconstruction
open scoped Topology CompactlySupported

namespace PriorityBase.AHVRPNT

/-- The two reconstruction conclusions of the conductor-one amendment,
at a specified nonzero modulus and character. -/
def CharacterReconstruction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop :=
  ContinuedPrimeReconstruction χ ∧
    ∀ f : C_c(ℝ, ℝ),
      Tendsto (fun X : ℕ => weightedStatistic
        (fun t => (primeMomentResponse χ (width X) t).re) f)
        atTop (𝓝 (zeroStatistic χ f))

/-- A witness for this one primitive character suffices for both reconstructions. -/
theorem reconstruction_of_characterWitness {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) {ι : Type} {γ : ι → ℝ}
    (w : AHVR.CharacterWitness χ ι γ) : CharacterReconstruction χ := by
  refine ⟨AHVR.zeroCountingMeasure_from_continuedPrimePowers_of_witness χ hp w, ?_⟩
  intro f
  simpa only [primeMomentResponse_eq_taylorResponse χ hp] using
    AHVR.zeroCountingMeasure_from_taylorPrimePowers_of_witness χ hp w f

theorem reconstruction_of_ahvr (h : AHVR.ArithmeticHilbertVectorResolvent)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) :
    CharacterReconstruction χ := by
  obtain ⟨ι, γ, w⟩ := h q χ hp
  exact reconstruction_of_characterWitness χ hp w

/-- The native principal witness discharges the hypothesis at conductor one. -/
theorem reconstruction_level_one : CharacterReconstruction (1 : DirichletCharacter ℂ 1) :=
  reconstruction_of_characterWitness _ DirichletCharacter.isPrimitive_one_level_one
    AHVR.principal_character_ahvr

#print axioms reconstruction_of_characterWitness
#print axioms reconstruction_of_ahvr
#print axioms reconstruction_level_one

end PriorityBase.AHVRPNT
