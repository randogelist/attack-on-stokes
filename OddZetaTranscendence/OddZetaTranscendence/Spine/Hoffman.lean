import OddZetaTranscendence
import OAI.NumberTheory.Transcendence.MixedTate.HoffmanBasis

namespace OddZetaTranscendence

/-- The coordinate indexed by some j is the value at 2j + 3. -/
theorem coordinate (j : ℕ) :
    Transcendental ℚ (riemannZeta (2 * (j : ℂ) + 3)) := by
  have h : Transcendental (algebraicClosure ℚ ℂ)
      (riemannZeta (2 * (j : ℂ) + 3)) :=
    OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta.transcendental
      (some j)
  exact h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective

end OddZetaTranscendence
