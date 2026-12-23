# PreLean pass 14 — repair the projection-cost inference

Base: d01d89c61dc4833cba5c5cb43deb05e4445d76ee
Target: CX_GIGA_GP -> M_URH IntegratedPotential -> selectedUniversal
Mode: B-Tier / pre-lean

## 1. Correction to pass 13

The field-by-field GPFit -> IsFitFamily argument is a viable same-twist
construction, but the earlier claim that it gives the exact identity
projectionCost = gpProjection was too strong.

In RHRed.GIGAGP.Spine.FitFamily, the definition is

  projectionCost o A d p :=
    d * sum j in A, (o.denominator_le j).choose p.

The proof of IsFitFamily.denominator_le supplies an existential triple
(gamma, B0-bound, local-tests). Classical.choose in projectionCost
selects a witness from that existential. Constructing the existential
using gamma(p)=gpLoose(D,p) does not by itself establish that the selected
.choose is pointwise equal to gpLoose.

Consequently, pass 13's calculation

  projectionCost = d * card(A) * gpLoose = gpProjection

requires an explicit witness-control theorem that has not been supplied.
Do not promote this equality to BX yet.

## 2. Safer reduction: bypass projectionCost o A d

The generic theorem GPArithmetic.deficiency_bound accepts an arbitrary
prime-cost function proj : Nat -> Real; it does not require
projectionCost o A d.

Use proj(p) := gpProjection(D,p). The exact native local bound already
gives ||i(Wstar)|| <= exp(2*gpIndex(D,nt,p)+gpProjection(D,p)).

The global sum is handled directly from the explicit GIGA budget:

  sum_{p in S} gpProjection(D,p)
    <= (rowDim*m*(r+k))*B0.

This follows from gpProjection's definition and gpLoose_sum. It avoids
the arbitrary existential witness selected by projectionCost.

Thus the proposed replacement is a specialized wrapper around
deficiency_bound, not a call to fit_deficiency_bound.

## 3. Height of inverseProduct

For the chosen GPFit theta, each ramified inverse ratio has the local bound

  ||i(ratio(theta^j,s)^(-1))||
    <= exp(9*crudeUnit(D,p)*log p).

The source A01.prime_budgets proves the finite-prime sum bound

  sum_{p in S} 9*crudeUnit(D,p)*log p <= D.x^999.

HeightLe.of_le therefore supplies the height of each inverse ratio.
HeightLe.pow and HeightLe.prod then give the height of finite
inverseProduct. The sum bound is currently the second conjunct of a
private prime_budgets theorem in RHRed.AHVRSeven.Spine.A01. Expose this
exact conjunct as a public helper, or copy its proof into a small
attachment module.

## 4. What still blocks the useful hrow

The generic deficiency_bound requires

  ||i(Wstar)|| <= ||i(Y)|| * exp(2*e(p)+gpProjection(p))

on every deficient prime, with Y=inverseProduct.

The native certificate supplies only

  ||i(Wstar)|| <= exp(2*e(p)+gpProjection(p)).

The extra ||i(Y)|| cannot be inserted unless it is known to be at least
one, or a separate one-prime/local comparison proves the stronger bound.
The GPFit inverse-ratio upper bounds do not alone imply this lower bound.

The existing OnePrimeDenominatorTransfer.one_prime_controls_all is only
a finite abstract implication. Its required maximizing prime and strict
local estimate have not been constructed from the GIGA certificate and
the actual ramified-use data.

Do not use the empty-use choice as a closure route: it sets Y=1, but the
resulting residual estimate can be tautological and does not provide
the M_URH signed integrated-potential estimate.

## 5. Scalar compatibility remains independent

The prescribed CX scalar is still Wstar=A0*Zplus in the proposed
analytical instantiation. The M_URH dyadic scalar 2^(-Z) is a separate
encoding. Neither algebraicity of Wstar nor residual=1 proves equality
or a controlled quotient between them.

The required bridge must retain the actual archimedean and p-adic
normalizations and all ramified/local factors.

## 6. Active WX register

WX01 — GIGA scalar/provider coupling and useful nonempty-use hrow:
- establish the exact A0*Zplus to frozen M_URH statistic relation;
- construct the actual ramified-use data and auxiliary polynomial;
- prove the extra inverseProduct local comparison at deficient primes;
- derive the uniform integrated-potential bound.

WX02 — RowCalibration for the actual selectedUniversal obstruction rows.

WX03 — exact two-way Coverage for the selected receiver.

Subbridge GPFit -> IsFitFamily remains a candidate on-paper derivation,
but the projectionCost equality from pass 13 is withdrawn pending explicit
witness control. The explicit gpProjection sum estimate is the safer route.

## Evidence

- Existing deficiency_bound, fit_deficiency_bound, GPFit.ratio,
  gp_inverse, gpLoose_sum, and A01.prime_budgets source inspected.
- No new theorem compiled.
- No endpoint promoted to BX by this pass.
- No worker assignment or CI submission.
- No CX-only URH implication established.

Remaining WX endpoints: 3.