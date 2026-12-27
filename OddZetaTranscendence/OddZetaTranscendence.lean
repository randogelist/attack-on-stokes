import Mathlib

def OddZetaTranscendence.Statement : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Transcendental ℚ (riemannZeta (2 * (k : ℂ) + 1))
