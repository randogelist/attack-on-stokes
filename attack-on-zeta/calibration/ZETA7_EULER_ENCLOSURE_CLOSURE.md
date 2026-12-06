# Zeta(7) classical Euler-enclosure closure candidate

Classification: PREPARED_SOURCE. No native compiler result yet.
New module: OddZetaConditional.Zeta7EulerEnclosure.
Target: +OddZetaConditional.Zeta7EulerEnclosure:leanArts

## Source repair

Static review of the original candidate identified a false final equality
in etaTerm_norm_integral_le: the majorizing integral is
(65/64)*reciprocal(n), not 3*reciprocal(n). The source now calculates
the exact value and then proves the intended inequality by nonnegativity.
The same repair batch corrects the Gamma numeral tactic syntax, the
comp_injective reindexing binder, the explicit rate-at-least-one proofs,
and the reserved identifier `partial` (renamed `eulerPartial`).

These are source corrections, not native compiler diagnostics or a work pass.
The fixed-depth extension is documented in
[ZETA7_DIAGONAL_EULER_EQUIVALENCE.md](ZETA7_DIAGONAL_EULER_EQUIVALENCE.md).

This candidate preserves the existing EulerCertificate definitions at
6c65d57f2303cdd08186e3ef9b2800b3eedbd6fc. It supplies an explicit proof body of EulerEnclosure,
rather than adding a custom axiom. The proof uses the pinned
Mathlib db584cd6d46c92f209a44c0f1c829460d327499d Gamma formula
Real.integral_rpow_mul_exp_neg_mul_Ioi, the p-series convergence theorem,
the actual zeta Dirichlet series, and
integral_tsum_of_summable_integral_norm.

## Analytical proof

On t>0 let w(t)=t^6 exp(-t)/720 and x=exp(-t). The Gamma scaling
identity gives integral t^6 exp(-c*t)/720 = c^-7 for c>0.
Define the absolutely integrable series of differences
 F_n(t) = t^6/720 [exp(-(n+1)t)-2 exp(-2(n+1)t)].
Its integrated norm is at most (1+2/128)/(n+1)^7 <= 3/(n+1)^7.
Pointwise summing the two geometric series gives
 sum F_n(t) = w(t)/(1+x).
The sum of the integrals is (1-2/128) zeta(7).
Therefore integral w/(1+x) = (63/64) zeta(7).

The binomial expansion gives
 integral w(t)(1-x)^j = sum_(r<=j)(-1)^r binom(j,r)/(r+1)^7 = d_j.
Set S_J=sum_(j<J)d_j/2^(j+1).
At every t>0,
 w/(1+x) - sum_(j<J) w(1-x)^j/2^(j+1)
   = [w/(1+x)] * [(1-x)/2]^J,
which lies between zero and w/2^J.
Integration gives 0 <= (63/64) zeta(7)-S_J <= 2^-J.

For r<=j<J the positive integer r+1 divides J!, so the
differenceNumerator definition has real readout (J!)^7 d_j.
Multiplying by the dyadic weights proves
 A_J/D_J=(64/63) S_J, W_J/D_J=(64/63)2^-J.
Consequently the existing integer enclosure is correct.

## Endpoints

ZETA7_EULER_ENCLOSURE : EulerEnclosure
ZETA7_FROM_EULER_COFINALITY :
  CofinalEulerCertificate -> Irrational (oddZeta 3).

These are candidate declaration types and proof bodies, not verified
exports or certified binaries. The first is a classical theorem, not
an arithmetic conjecture. The second still requires the cofinal
integer certificate. The older finite checker and all prior
receivers remain unchanged. No cofinality proof, unconditional
irrationality, new custom axiom, or unfinished proof term is supplied.

No assistant-local Lean/Lake/kernel audit, explicit hashing, provider
pin or project goal change, or new compiler request. Native checking
requires an explicitly assigned worker for this target.
