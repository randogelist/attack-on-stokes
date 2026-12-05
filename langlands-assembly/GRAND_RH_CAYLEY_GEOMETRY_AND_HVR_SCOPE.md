# Grand RH: Cayley geometry and historical HVR scope

Prepared source only. The existing immutable E06 V3 audit is not modified
or resubmitted by this batch.

## Exact zero readout

For s with Re(s)>1/2, let w=(s-3)/(s+2). The denominator is nonzero and

  |s+2|^2 - |s-3|^2 = 10 Re(s)-5 > 0.

Hence |w|<1. The identities

  1-w=5/(s+2)
  3+5w/(1-w)=s

give the inverse of the actual registered Cayley map. If the standard
L-function vanishes at s in the right half of the critical strip,
the registered regularized product Q(s)L(s) also vanishes there.
Thus the rightZeroReadout field of CayleyAnalyticData can be supplied
from these elementary lemmas. Holomorphy of the actual pole-regularized
extension and nonvanishing of its center remain genuine analytic inputs.

## Obstruction to raw normalized positive HVR moments

The historical HVRPositiveResolvent records a probability measure on
[0,1] and actualNormalizedMoment k = integral q^k d sigma(q).
Its zeroth moment must be 1. The frozen cutoff at k=0 is 1, so the
prime sum over n=2,...,1 is empty and T_pi,0 equals the pole-factor
logarithmic derivative's value at the Cayley center.

For a pole-free datum with Q=1 this is 0. For the canonical zeta pole
factor Q(s)=s-1, s(0)=3 and s'(0)=5, so it is 5/2. Therefore raw equality
of every T_pi,k to probability-normalized HVR moments cannot be the
universal automorphic lift under these normalizations. In addition,
the actual coefficients may be complex. The on-paper zeta example
is not a separate formal theorem in this module.

Keep complex positive-order circle moments and free zeroth mass in AAUR.
The weighted HVR domination alternative is mathematically viable, but
the historical measure need not have support approaching 1. If it does,
then its moments m_k satisfy m_k >= delta_r r^k for each 0<r<1, with
delta_r=sigma([r,1])>0. Given subexponential growth and a fixed b>1,
choose q in (1,b) and r in (q/b,1). Then
 |T_pi,k|/b^k <= C_q (q/b)^k <= (C_q/delta_r) m_k.
Conversely weighted domination implies subexponential growth because
m_k<=1. Under this support condition it is an equivalent criterion,
not an unconditional arithmetic bound. The existing registered
endpoint does not assert that support condition.

The new module depends only on the already compiled transport spine.
It does not replace any existing theorem, alter the frozen statistic,
claim a new custom axiom, or add another pending dependency to the
active E06 audit. Native verification of this candidate remains open.
