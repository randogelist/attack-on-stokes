# Concrete principal zeta realization

Prepared source only; native verification pending. The active E06 V8
request is preserved unchanged. This module imports the V7-passed
Taylor equivalence rather than the pending V8 exchange.

The datum is the actual Mathlib riemannZeta with unit datum type,
identity contragredient, Dirichlet coefficients 1 for positive n,
actual Möbius inverse coefficients, actual von Mangoldt coefficients,
and Q(s)=s-1. The unused Hardy smoothing order is set to one, with no
Hardy-membership assertion.

Pinned Mathlib supplies ordinary absolute von Mangoldt convergence
for Re(s)>1 and its actual negative zeta logarithmic derivative:
ArithmeticFunction.LSeriesSummable_vonMangoldt and
ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div.
It also supplies the zeta functional equation and nonvanishing for
Re(s)>=1 (the totalized value at 1 is not used as the regularized
value). The new module prepares exact adapters to the registered
absolute prime moment, ordinary Dirichlet-series HasSum and strip
reflection interfaces.

Write Lambda0(s)=completedRiemannZeta₀(s), the entire modification
Lambda(s)+1/s+1/(1-s) away from the poles, as encoded in Mathlib's identity
Lambda(s)=Lambda0(s)-1/s-1/(1-s). Define
 Z(s)=((s-1)(Lambda0(s)-1/s)+1)/Gamma_R(s).
For s!=0,1 this is (s-1)zeta(s). It has Z(1)=1 and is holomorphic
for Re(s)>0 by analyticity of Lambda0 and of the reciprocal of
Gamma_R. Its Cayley composition is the genuine regularized function,
including the value at the removed pole. The forward Cayley
half-plane geometry and the center germ are explicit in the source.
The classical boundary/right-half-plane nonvanishing and Z(1)=1
give exact disk-zero readout without assuming absence of zeros
in the open critical strip.

The final conditional theorem is the principal strip RH equivalence
with the actual finite prime-Laguerre bound, given ExponentialTail
for this concrete datum. It is not a theorem asserting that bound.
The remaining local Euler-to-Cayley normalization and V8 coefficient
identity must be connected and verified before the tail hypothesis
can be removed. This source is not an all-automorphic provider
or a construction of CompletedData. No unconditional RH claim,
new custom axiom, placeholder or dependency-pin change.
