# Ordinary Euler logarithmic derivative: exact Cayley normalization

Prepared source only; native verification pending. The active E06 V9
request is preserved unchanged. No new native request in this batch.

For s(w)=3+5w/(1-w), s'(w)=5/(1-w)^2 whenever w != 1.
In the ordinary Euler half-plane Re(s)>1, with Q and L differentiable
and nonzero, the chain/product rules give

 (poleLogDerivative(w)-cayleyLogDerivative(w))/5
   = (-L'(s(w))/L(s(w)))/(1-w)^2.

For n>=2, the positive integer complex power is
 n^s(w)=n^3 exp(log(n) 5w/(1-w)).
Thus each ordinary Dirichlet term Lambda(n)/n^s(w), divided by
(1-w)^2, agrees exactly with the previously registered
primeCayleySummand. At n=0 the LSeries term is zero by definition.
At n=1 the genuine von Mangoldt coefficient is zero.

GrandRHOrdinaryEulerBridge prepares this generic local bridge from
ordinary Euler logarithmic-derivative data, the chain rule, and
nonvanishing and differentiability in Re(s)>1. It constructs the
Cayley germ for the actual zeta datum using pinned Mathlib facts.
It then combines the pending scalar generating formula, compiled
Euler-Taylor exchange, concrete absolute moment and actual pole
continuation to prepare zeta_nativeContinuationInputs.

The new proposed endpoint ZETA_STRIP_RH_IFF_AAUR has no explicit
analytic provider or arithmetic tail hypothesis. It is an
equivalence between the actual zeta open-strip RH statement and
AAUR of the fixed finite prime-Laguerre sequence. No inhabitant
of either side is asserted. An equivalence with Mathlib's global
RiemannHypothesis statement additionally needs the classical
localization of nontrivial zeros to the open strip; that adapter
is not claimed in this module.

The actual automorphic universal realization and the arithmetic
cancellation estimate remain open. No new custom axiom, placeholder,
dependency change, or evidence promotion is made. The V9 concrete
zeta provider and scalar Laguerre generation still require
native compilation; this module additionally depends on those
candidates. Previous work-pass evidence is preserved.
