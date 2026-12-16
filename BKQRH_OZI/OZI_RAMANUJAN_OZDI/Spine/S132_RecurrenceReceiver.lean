import OZI_RAMANUJAN_OZDI.Spine.S69_LatticeReceiver

namespace OZI_RAMANUJAN_OZDI

/- S126–S131: paper Newton identities, Satake recurrence, finite Hankel
rank, positive zeta moment Hankel matrices and infinite rank obstruction.
Not formalized here. S133–S134: relation-dependent quotient and genuine
global automorphic admission remain OPEN. -/

def SatisfiesRecurrence
    (T : ℕ → ℂ) (q : Finset ℕ) (c : ℕ → ℂ) (h : ℕ) : Prop :=
  ∀ n : ℕ, h ≤ n → T n = ∑ j ∈ q, c j * T (n - j)

theorem recurrence_obstruction
    (T : ℕ → ℂ) (q : Finset ℕ) (c : ℕ → ℂ) (h n : ℕ)
    (hn : h ≤ n)
    (hRec : SatisfiesRecurrence T q c h)
    (hDefect : T n ≠ ∑ j ∈ q, c j * T (n - j)) :
    False := by
  exact hDefect (hRec n hn)

#print axioms recurrence_obstruction
end OZI_RAMANUJAN_OZDI
