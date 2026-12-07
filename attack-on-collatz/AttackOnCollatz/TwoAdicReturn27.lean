import AttackOnCollatz.Constructive27
import AttackOnCollatz.OddRunValuation

/-!
# Two-adic depth target for first returns to `20 mod 27`

This module freezes the intended fine component of the lexicographic return
measure:

    depth(n) = v₂(n + 1).

The coarse component remains a natural-valued phase to be synthesized from a
finite residue automaton.  The theorem does not assert that the required
lexicographic decrease already holds; it exposes that statement as the single
new dynamical input after the two capture clauses.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Fine return depth suggested by the exact all-odd-run identity. -/
def twoAdicReturnDepth (n : ℕ) : ℕ :=
  padicValNat 2 (n + 1)

/-- The proved odd-run budget, expressed using the named return depth. -/
theorem allOddPrefix_length_le_twoAdicReturnDepth (k n : ℕ)
    (hodd : AllOddPrefix k n) :
    k ≤ twoAdicReturnDepth n := by
  exact allOddPrefix_length_le_padicValNat k n hodd

/-- Bad-orbit capture plus phase/`v₂(n+1)` lexicographic descent implies the
root Collatz conjecture. -/
theorem TWO_ADIC_LEX_RETURN_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (phase : ℕ → ℕ)
    (hMeasure : NatLexReturnMeasure27 phase twoAdicReturnDepth) :
    CollatzConjecture :=
  NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
    hCapture phase twoAdicReturnDepth hMeasure

/-- The two explicit `20 mod 27` capture inputs plus phase/`v₂(n+1)` descent
imply the root Collatz conjecture. -/
theorem MONKS_AND_TWO_ADIC_LEX_RETURN_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (phase : ℕ → ℕ)
    (hMeasure : NatLexReturnMeasure27 phase twoAdicReturnDepth) :
    CollatzConjecture :=
  MONKS_AND_NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
    hdiv hcycle phase twoAdicReturnDepth hMeasure

end AttackOnCollatz
