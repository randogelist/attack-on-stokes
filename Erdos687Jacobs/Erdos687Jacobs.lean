import Erdos687Jacobs.Spine.Transfer
import Erdos687Jacobs.LeftToSolve.Attach687

namespace Erdos687Jacobs

/-- Conditional A-Tier root: the quadratic Jacobsthal input is an explicit
hypothesis; the CRT and prime-covering transfer are proved in Spine. -/
theorem ERDOS687_JACOBSTHAL_PRIMORIAL_TRANSFER
    (hJ : Spine.JacobsthalQuadratic) :
    ∃ C : ℝ, 0 < C ∧
      ∀ x : ℕ, 2 ≤ x →
        ∀ a : ℕ → ℕ,
          ∃ m : ℕ, (m : ℝ) ≤ C * (Nat.primeCounting x : ℝ) ^ 2 ∧
            ∃ i : ℕ, i < m ∧
              ∀ p ∈ Nat.primesLE x, i % p ≠ a p % p :=
  Spine.quadraticCoveringTransfer hJ

end Erdos687Jacobs
