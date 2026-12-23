# PreLean pass 10 — fixed-scalar CX and one-coefficient-prime reduction

## CORRECTION: distinguish assuming CX from deriving CX

The Lean endpoint `CX_GIGA_GP Wstar` is already fixed-scalar:

    ∀ Q D, FixedScalarGIGAAdmission D (Wstar Q D).

`cx_giga_gp_nativeCertificate` therefore supplies the native certificate
for that exact prescribed scalar `Wstar Q D`.

If the target is conditional on the fixed-scalar CX premise with
`Wstar(Q,D) = A0(Q,D) * Zplus(Q,D)`, then the proof does NOT need to
derive the separate existential `gp_rows` scalar

    W_E01 = gpPplus(D) * w

and prove `W_E01 = W_analytic` as an additional theorem. That equality is
needed only if one is trying to derive the fixed-scalar CX premise from
the existential `gp_certificate` construction. It is not a separate
obligation after the fixed-scalar CX premise itself is granted.

This removes the old scalar-matching task from the conditional deduction,
provided the exact analytic definition of `Wstar=A0*Zplus` is authenticated
and fixed independently of certificate witnesses.

## What remains at the selected coefficient prime

The fixed-scalar certificate supplies algebraicity, the reduced norm
denominator, the exponent table, and the same-scalar local/archimedean
certificate bounds. The one-coefficient-prime argument then selects
`p_*` from the denominator of

    W_analytic = A0 * Zplus.

Put `F=Q(W_analytic)`, `nF=[F:Q]`, and

    s_p = log |Norm_F/Q(W_analytic)|_p / nF,
    omega_p = 2*e_p + E_p + log(p)/p^2.

Choose `p_*` maximizing `s_p/omega_p`. If, at one embedding over that
prime and one allowed common twist theta,

    lambda(A0 * Q_theta) <= 2*e_p*,
    lambda(Zplus / Q_theta) <= E_p*,

then additivity and maximality imply `s_p <= omega_p` for every
denominator prime. Summing gives

    log den_Q(Norm(W_analytic))/nF
      <= 2*Σ e_p + Σ E_p + Σ log(p)/p^2.

The finite correction sum is bounded by the convergent prime sum
`Σ_p log(p)/p^2`.

## New Lean endpoint

`URHGIGAPreLean/OnePrimeDenominatorTransfer.lean` formalizes the finite
max-ratio argument as `OnePrimeSelection` and proves
`one_prime_controls_all`.

The theorem is conditional on the selected prime, ratio-max property,
and the two local-cost inequality at that prime. It does not construct
the selected prime or the local twist.

## Revised WX01

Do not spend effort proving `W_E01 = W_analytic` inside the conditional
deduction if `CX_GIGA_GP` is explicitly instantiated at `W_analytic`.
Instead prove the exact selected-place hypotheses from the fixed-scalar
native certificate and the existing direct/inverse envelope bounds,
using the same twist, embedding, row and normalization:

1. recover the authenticated `A0`, `Zplus`, `Q_theta`, `e_p`, `E_p` data;
2. apply `cx_giga_gp_nativeCertificate` to `Wstar=A0*Zplus`;
3. extract its exact norm field, denominator and exponent table;
4. select `p_*` by the max-ratio lemma;
5. prove both local quotient inequalities at that same place/twist;
6. apply `one_prime_controls_all` and the selected-window remainder theorem.

The equality `W_E01=W_analytic` remains relevant only to a different
question: proving that the fixed-scalar CX premise follows from the
existential source construction. Do not mix that premise-derivation
question with the conditional theorem under CX.

## Relation to the finite-Laguerre route

The moving-scale finite-Laguerre route remains a valid alternate receiver
architecture, but it requires a coefficient-by-coefficient identification
with a fixed automorphic datum and a pole-Taylor remainder estimate.
The one-coefficient-prime route is currently the narrower GIGA-specific
route because its scalar, norm and selected denominator are already the
objects named in the GP-AHVRPNT one-coefficient construction.

## Remaining obligations

- Authenticate the exact analytic scalar definition and its shared
  Data/basis/lift/twist normalizations.
- Derive the two local quotient inequalities at the selected `p_*` for
  the same embedding and allowed twist.
- Establish arbitrarily late successful fourth-power windows with the
  fixed modulus `18480` and twist prime `d ≡ 9239 (mod 18480)`.
- Determine exact primitive-character/Dedekind coverage; one fixed
  twisted family is not all-field Dedekind RH.
- Construct the forward Dedekind/Grand/Universal zero transports, or
  an exact direct universal zero-defect domination.

## Evidence

- Fixed-scalar CX definition and native-certificate extractor source-read.
- One-prime finite max-ratio lemma published in Lean source; not compiled.
- Scalar-mismatch scope correction recorded; no claim that existential
  `gp_certificate` proves the fixed-scalar CX premise.
- O02 and finite-Laguerre alternatives remain documented.
- No new worker run, kernel verification, or proof promotion.
- CX-only URH remains unproved.