# Native circle density exchange and completed Grand RH

This extension of GrandRHNativeCircle removes the external
DensityFourierExchange premise from the circle-moment construction.
All theorem statements remain conditional on actual arithmetic summability
where needed. Earlier definitions and endpoints are retained.

For a complex sequence c and real b>1 let a_k=c_k/b^k and
S=sum_{k>=0}|a_k|. On the unit circle put
  H(z)=sum_{k>=1} a_k conj(z)^k,
  W(z)=1+2S+2Re H(z).
Absolute summability gives uniform convergence on the circle and the
bounds 1<=W<=1+4S. Continuity on the closed unit circle and a measurable
piecewise zero extension imply AE-measurability for the original density
with respect to any supplied circle Fourier base. No claim is made about
convergence outside the circle.

For a fixed k>0, the jth harmonic term is
  (a_j conj(z)^j + conj(a_j) z^j) z^k  (j>0).
Its norm is bounded by 2|a_j| on the circle. The norm integrals are
summable against the normalized base measure. A genuine HasSum identity,
complex conjugation as a continuous linear map, and
integral_tsum_of_summable_integral_norm derive the Fourier exchange.
Orthogonality yields the kth coefficient. The actual positive measure is
measure.withDensity(ofReal W); its finiteness, support and moments use the
same normalized circle construction as the earlier module.

The new theorem circleMoments_iff_weightedL2_native has no abstract
Herglotz, circle-base or density-exchange assumption: it consumes the
nativeCircleFourierBase constructed from pinned Mathlib and the proved
Fourier integration lemmas. This is a source candidate, not an observed
native pass. The previous request for revision 484eb769 was still running
at the latest single inspection; earlier 592cc406 failed on the already
addressed complex-real coercion in the transport module. This module
does not claim to fix any unobserved diagnostics.

The forward completed-RH capstone needs actual universal
AutomorphicCircleMoments, CompletedData, ExactCompletedCoverage,
ExponentialTail and TaylorObstruction. The reverse equivalence also
consumes NoRightZeroTaylorControl and CompletedRightExactness.
The principal remaining mathematical estimate is still the weighted
prime-Laguerre square summability for all automorphic data and b>1.
No full automorphic universe, unconditional arithmetic bound or RH proof
is manufactured. The actual L² multiplication operator/resolvent
construction remains a subsequent step, not a result of this module.

No custom axiom, sorry, toolchain change, provider change or evidence
promotion. Existing native audit target and assigned worker preserved.
