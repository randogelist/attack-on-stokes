import AHVRWitnessData

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {ι : Type} {γ : ι → ℝ}

/-- Recover the arithmetic Poisson identity from the two normalized amplitude derivatives. -/
theorem poissonIdentity_of_characterWitness (w : CharacterWitness χ ι γ) :
    PoissonIdentity χ γ := by
  classical
  intro t a ha
  have hpos := w.amplitude_pos t ha
  have he := (Character.amplitude_hasDerivAt_of_ne_zero χ t hpos.ne').unique (w.ode t a ha)
  rw [(diagonalResolvent_columns_hasSum w.referenceSummable t ha).tsum_eq] at he
  have hc := mul_right_cancel₀ hpos.ne' he
  have hv : (characterResponse χ (chart a t)).re = a * resolventTrace γ t a := by
    change 2 * (characterResponse χ (chart a t)).re = 2 * a * resolventTrace γ t a at hc
    linarith only [hc]
  rw [hv]
  unfold resolventTrace
  apply ((resolventWeight_summable w.referenceSummable t ha).hasSum.mul_left a).congr_fun
  intro i
  simp [resolventWeight, sub_sq_comm (γ i) t, div_eq_mul_inv]

end AHVR.PrimeReconstruction
