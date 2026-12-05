# Grand RH Taylor obstruction via holomorphic ODE uniqueness

Prepared source only; matching native build and audit pending.

Let F be the exact pole-regularized standard automorphic L-function
composed with the existing Cayley map w -> 3+5w/(1-w).
Assume F is analytic in the unit disk and F(0) is nonzero.
Write c_k for the actual Taylor coefficients of F'/F at zero.
For an actual disk zero z, choose r=(1+|z|)/2 and b=1/r>1.
If |c_k|<=Cb^k for all k, then |c_k| r^k<=C.
Mathlib's ofScalars power series therefore has radius at least r.
Its sum G is analytic on the radius-r disk and coincides with F'/F
near zero by the actual Taylor expansion. The identity principle
gives F'=FG throughout the connected disk.
If F vanishes at z, its analytic order m is finite (otherwise the
identity principle contradicts F(0)!=0). The derivative has order
m-1, while FG has order >=m, a contradiction.
Thus for this fixed b>1 and every C>=0, some k has
 C b^k < |c_k|.

The receiving module derives TaylorObstruction from CayleyAnalyticData:
the pole-regularized holomorphy, nonzero center, and right-half zero
readout remain explicit analytic interfaces. This is not a proof of
those interfaces for a concrete universal automorphic category.

The arithmetic and spectral routes preserve their existing statements.
The final receiving theorem uses the already compiled PrimeTail
conditional reduction, with PrimeLaguerreIdentity,
AbsolutePrimeMomentSummability, LaguerreTailEnvelope, CayleyAnalyticData,
AutomorphicHVRTransfer and exact completed automorphic coverage.
No new custom axioms, placeholders, target change or claim of
unconditional Grand RH. The universal arithmetic estimate remains open.

The E06 V2 build compiled GrandRHNativeCircle and GrandRHPrimeTail,
then stopped in GrandRHNativeDensity. The density repair is in
566e96d8cec6687eb2510586aad3f325e39faaf6. This extension and that repair
require a fresh immutable request on the assigned E06 worker.
