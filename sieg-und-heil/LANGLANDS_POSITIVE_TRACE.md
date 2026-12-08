# Positive resolvent trace and zero-copy counting measure

Status: B-Tier prepared source; all new modules are uncompiled.

## Atomicity and summability

The nonzero entire function F has a countable zero set: the analytic
identity principle gives a codiscrete complement, each compact ball
contains only finitely many zeros, and the countable compact exhaustion
covers the plane.

The critical trace is carried by those real ordinates t for which F(it)=0.
Exact atom multiplicity and countable conull support identify the entire
measure with the sum of Dirac measures on the multiplicity-copy type
ZeroCopy D = Sigma t : R, Fin (multiplicity(F,it)).
This step does not use conservation. Under conservation the full divisor
ordinate measure agrees with that critical trace.

The existing integrability of B/(B^2+t^2) at the registered anchor B>0
supplies a genuine HasSum over the multiplicity copies. Its sum is the
registered AHVRPNT arithmetic limit. Conservation and the existing
Hadamard decomposition identify the sum with Re(F'(B)/F(B)).

## Actual positive imaginary resolvent

For the unbounded diagonal graph T, let R = (T-iB I)^(-1).
Use the actual Hilbert-space adjoint to define
    Im R = (R-R*)/(2i).
Testing the adjoint against the canonical coordinate vectors gives its
diagonal entries. The imaginary part is the bounded diagonal multiplier
with positive entries p_j = B/(B^2+t_j^2).

The finite-coordinate projection P_j has operator norm at most one
and range contained in the span of the j-th unit vector. The term
p_j P_j has norm bounded by p_j. Summability of the nonnegative p_j
therefore gives an absolutely summable rank-one expansion, and
continuous coordinate evaluation identifies its sum with Im R.

This is a concrete nuclear (positive diagonal trace-class) criterion
and its exact scalar trace readout, expressed via rank-one maps and
HasSum, rather than a claimed use of a native general Schatten-class
or operator-trace API. It does NOT assert trace class of R itself.
No independent prime-side construction of T or unitary identification
with the historical AHVR operator is claimed.

## Endpoint

    MasterPackage.LanglandsPositiveTrace.
      ROOT_IFF_CONSEQUENCES_AND_POSITIVE_TRACE

The original four-sector master, previous Langlands consequences,
resolvent family, and positive trace certificate use the same explicit
providers. The master proposition itself is unchanged.

Prepared target (not submitted):
    +MasterPackage.LanglandsPositiveTrace_uncompiled:leanArts

Files:
- MasterPackage/LanglandsAtomicTrace_uncompiled.lean
- MasterPackage/LanglandsPositiveTrace_uncompiled.lean
- MasterPackage/LanglandsUnifiedSurface_uncompiled.lean

No new explicit axiom or admitted proof on source inspection.
Native compilation and transitive axiom verification remain outstanding.
No goal/pin change, worker dispatch, kernel check or evidence promotion.
