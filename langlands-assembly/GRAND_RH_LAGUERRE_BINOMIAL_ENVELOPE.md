# Grand RH: finite-binomial prime-Laguerre envelope

Prepared source only; native verification pending. The existing E06 V4
request remains pinned and unchanged.

For x>=0 the ordinary binomial theorem gives
 choose(k+1,j+1) * 4^(j+1) <= 5^(k+1) for j<=k.
Hence the absolute value of the actual finite Laguerre polynomial
is at most (5/4) 5^k sum_{j=0}^k (x/4)^j/j!,
and therefore at most (5/4) 5^k exp(x/4).
This sharpens the former 25/16 constant and avoids requiring the full
Laguerre generating-function identity.

For n>=2 outside the frozen finite prime sum, n>exp(4k).
With W_n=|Lambda_pi(n)|/n^(5/4), the actual term is bounded by
 (5/4) 5^k W_n n^(-1/2)
 <= (5/4) (5/e^2)^k W_n
 <= (25/16) (677/1000)^k W_n.
The last numerical inequality is certified by an explicit ten-term
lower Taylor sum for exp(2). Terms with n<2 are zero by definition.
Thus LaguerreTailEnvelope is a mathematical theorem of the registered
scalar definitions, independent of the automorphic data.

The prepared Lean module GrandRHLaguerreEnvelope imports only
GrandRHPrimeTail. It derives ExponentialTail from PrimeLaguerreIdentity
and AbsolutePrimeMomentSummability, using the previously compiled
generic tail receiving lemma. No new custom axiom or change to the
arithmetic statistic. The module is not yet a compiler-verified result.

## Relation to the parallel HVR packet-cell readout

The historical packet interface in GrandRHHVRPacketCellReadout requires
packet(D,k,0)=finitePrimeLaguerre(A,D,k) and subexponential row variation.
This is sufficient for the weighted L2 criterion. However an arbitrary
packet of this type is not an independent arithmetic certificate:
given any subexponential sequence T_k one can set F(k,0)=T_k and
F(k,j)=0 for j>0. Its variation is exactly |T_k|. Conversely single-cell
readout bounds |T_k| by variation. Thus unrestricted existential packet
readout is equivalent to the original subexponential condition.

A genuine historical bridge must identify the cell of a packet whose
variation bound is proved independently for the actual automorphic data.
Neither the new scalar envelope nor the historical principal HVR
normalization supplies that identification. The universal cancellation
bound remains open.

No new compiler job is queued by this preparation. Existing V4 audit
and all dependency and provider pins are preserved.
