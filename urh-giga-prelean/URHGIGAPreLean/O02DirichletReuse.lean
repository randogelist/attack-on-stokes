import URHCXSpine.Spine.Arithmetic
import RHNative.CompactPrimeError
import RHRed.GIGAGP_E01.CX_GIGA_GP

/-!
# O02 arithmetic-side reuse: compact prime-error → Dirichlet zero line

This module reuses the exact all-parameter prime-error endpoint already
present in the compact GRH source. It supplies the CX_1 input of the
reciprocal spine and therefore the all-character Dirichlet zero-line result.

Important evidence distinction:
- this route does NOT use CX_GIGA_GP;
- it does NOT prove GALOIS_DEDEKIND_RH for arbitrary nonabelian fields;
- the finite-factorization → cyclotomic/abelian Dedekind bridges remain
  separate project obligations.

The wrapper theorem with a CX_GIGA_GP argument is included only to show
logical compatibility with the user's one-premise target; the proof itself
uses the existing compact prime-error theorem, not the GIGA hypothesis.
-/

set_option autoImplicit false
noncomputable section

namespace URHGIGAPreLean

/-- The compact prime-error theorem supplies the exact arithmetic input
required by the reciprocal Dirichlet spine, for every admissible P and ε. -/
theorem compact_prime_error_supplies_CX1 :
    URHCXSpine.CX_ARITHMETIC_CI_RUN := by
  intro P ε hε
  exact RHNative.CompactPrimeError.eventually_primeError_le_rpow P hε

/-- Existing reciprocal-spine endpoint: all Dirichlet L-function zeros in
the open critical strip lie on the critical line. -/
theorem dirichlet_zeros_on_line_of_compact_prime_error :
    URHCXSpine.DirichletLZerosOnLine :=
  URHCXSpine.dirichlet_of_CX_1 compact_prime_error_supplies_CX1

/-- Logical wrapper over CX_GIGA_GP. The premise is not used: the
Dirichlet conclusion already follows from the separately imported compact
prime-error theorem. This is not a GIGA-to-Dedekind bridge. -/
theorem dirichlet_zeros_on_line_of_CX_GIGA_GP
    {Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ}
    (_hCX : GPArithmetic.CX_GIGA_GP Wstar) :
    URHCXSpine.DirichletLZerosOnLine :=
  dirichlet_zeros_on_line_of_compact_prime_error

end URHGIGAPreLean
