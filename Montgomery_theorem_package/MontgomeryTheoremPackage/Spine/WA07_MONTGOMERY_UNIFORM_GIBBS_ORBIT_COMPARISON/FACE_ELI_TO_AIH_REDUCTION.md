# WA07-F — core ELI to character-AIH reduction

Status: B-Tier theoremic reduction / literature-port preparation.

## 1. Signed tuple grouping

For a signed tuple of core ordinates

  (gamma_j, sigma_j),  sigma_j in {+1,-1},

group equal ordinates and define

  k_gamma = sum_(j: gamma_j=gamma) sigma_j.

Then exactly

  sum_j sigma_j gamma_j = sum_gamma k_gamma gamma.

If the tuple is not coordinatewise balanced, some k_gamma is nonzero.
Moreover

  |k_gamma| <= k

for a tuple of length k. Therefore whenever k<=N(U), the full coefficient
budget in `CanonicalFaceCoreEffectiveLI` applies automatically.

This is why the AIH moment range k<=N(U) matches Lamzouri's ELI coefficient
budget exactly; no extra Diophantine assumption is needed.

## 2. Scalar block character bound

For omega != 0 and Y>1,

  K_[1,Y](omega)
    = exp(i omega(1+Y)/2)
      sinc((Y-1)omega/2).

Hence

  |K_[1,Y](omega)|
    <= min(1, 2/((Y-1)|omega|)).

The exact kernel formula is already prepared in
`OrbitFunctionalKernel_uncompiled.lean`; Mathlib supplies the elementary sinc
bounds.

## 3. Insert the core ELI gap

At one fixed slack r, put

  a_r = 1+1/(r+1),
  b_r = 1+epsilon_r,
  epsilon_r=1/[2(r+2)].

Then b_r<a_r.

The face horizon is

  Y = exp(T^a_r),

while the stretched-log core is

  U = T exp(-sqrt(log T)).

`CanonicalFaceCoreEffectiveLI` gives

  |omega| >= C_r exp(-U^b_r).

Therefore

  |K_[1,Y](omega)|
    <= C_r' exp(-T^a_r + U^b_r).

But

  U^b_r / T^a_r
    = T^(b_r-a_r) exp(-b_r sqrt(log T))
    -> 0.

Thus eventually

  -T^a_r + U^b_r <= -(2/3)T^a_r,

and hence

  |K_[1,Y](omega)| <= Y^(-2/3).

This is exactly the off-diagonal bound in `FaceCoreCharacterAIHAt`.

## 4. Consequence

The implication

  CanonicalFaceProfileCofinalEffectiveLI(P)
    -> CanonicalFaceProfileCofinalAIH(P)

is therefore theoremic once the following finite/asymptotic adapters are
formalized:

  EA01  signed tuple grouping identity;
  EA02  |k_gamma|<=k;
  EA03  scalar character-kernel inverse-frequency bound;
  EA04  U(T)^b/T^a -> 0 for b<a;
  EA05  harmless replacement of Y-1 by Y in the final bound.

No new number-theory conjecture occurs between ELI and AIH.

## 5. Stronger conclusion

Because the reduction uses only selected cofinal profile heights, the same
argument works for `CanonicalFaceProfileCofinalEffectiveLI`; eventual ELI at
every height is unnecessary.

Thus the safe face hierarchy is

  full ELI
    -> cofinal profile ELI
    -> cofinal character AIH
    -> sharp reciprocal-zero large deviation
    -> cofinal WA05.

Among these, the direct face research donor is the character AIH; ELI is one
sufficient arithmetic provider.

## 6. Evidence boundary

This document is a reduction, not a compiled proof. The actual zeta ELI/AIH
statement remains unproved.
