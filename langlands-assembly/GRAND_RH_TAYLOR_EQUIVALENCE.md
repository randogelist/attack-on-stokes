# Grand RH: reverse Taylor control via Cauchy expansion

Prepared source only; native verification pending. The existing E06 V6
request is preserved unchanged.

For an analytic F on the unit disk with F(0) nonzero, the already
compiled Taylor obstruction proves that subexponential growth of the
actual Taylor coefficients of F'/F excludes every disk zero of F.

Conversely if F is zero-free, G=F'/F is analytic on the disk.
Given b>1, set r=1/b and R=(1+r)/2. Mathlib's native Cauchy expansion
on the closed disk of radius R gives a power series of G whose radius
is at least R. Uniqueness of the actual Taylor germ identifies it with
the registered scalar Taylor series. The radius estimate at r<R gives
|c_k|<=C/r^k=C b^k. Thus the scalar equivalence does not need a separate
Taylor growth axiom.

For the actual holomorphic continuation supplied by
CayleyHolomorphicContinuation, germ equality preserves the original
registered Taylor coefficients. A reverse automorphic readout needs
ContinuationDiskExactness: every continuation zero in the disk comes
from a genuine standard-L zero in the right half of the open critical
strip. This excludes artificial zeros introduced by a pole factor and
requires the ordinary boundary/right-half-plane nonvanishing data.
It does not assume the absence of right-half-strip zeros.

The new theorem derives the formerly independent
NoRightZeroTaylorControl field from these exact inputs. The finite
arithmetic equivalence also retains the previously registered zero
reflection and tail inputs. No historical project axiom is invoked
by the intended scalar argument. The concrete continuation,
its exactness, universal automorphic coverage, prime coefficient
identity, absolute moment and arithmetic cancellation are not proved
by this development. No closure signal or final certification is
claimed for the new source.
