import Erdos687Jacobs.Spine.Transfer
import Erdos687Jacobs.Spine.OccupancyRecurrence
import Erdos687Jacobs.Spine.ConditionalClosure
import Erdos687Jacobs.Spine.D90Attempt
import Erdos687Jacobs.Spine.FrozenErdosMin
import Erdos687Jacobs.Spine.FrozenErdosMinMaximal
import Erdos687Jacobs.Spine.FrozenErdosMinAdjoint
import Erdos687Jacobs.Spine.FrozenErdosMinCauchy
import Erdos687Jacobs.Spine.FrozenErdosMinRealPairing
import Erdos687Jacobs.Spine.D111Attempt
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

/-- Conditional Maier-Pomerance closure from the explicit D12 survivor
certificate; no arithmetic content is inserted as an axiom. -/
theorem ERDOS687_D12_CONDITIONAL_CLOSURE
    (hD12 : Spine.D12Input) :
    LeftToSolve.ERDOS687_MAIER_POMERANCE :=
  Spine.conditional_maier_pomerance_of_D12 hD12


/-- Frozen PAP-687 is the sole prime-arithmetic input. Everything
downstream—from finite survivor construction through the selected
Maier-Pomerance conclusion—is proved in the Lean spine. -/
theorem ERDOS687_PAP687_CONDITIONAL_CLOSURE
    (hPAP : Spine.PAP687) :
    LeftToSolve.ERDOS687_MAIER_POMERANCE :=
  Spine.conditional_maier_pomerance_of_PAP687 hPAP


end Erdos687Jacobs
