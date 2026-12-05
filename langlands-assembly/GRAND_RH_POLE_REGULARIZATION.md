# Grand RH: actual holomorphic regularization at removed poles

Prepared source only. The existing V5 audit remains pinned and is
not modified or resubmitted by this preparation.

## Why this refinement is necessary

The arithmetic skeleton defines regularizedL by the literal product
Q(s)*L(s) of total complex-valued functions. In Lean this product is
zero wherever Q(s)=0, even when the genuine analytically regularized
value of Q(s)*L(s) is nonzero at a removed pole. The principal example
is Q(s)=s-1 for zeta: the holomorphic continuation has value 1 at s=1.
The preceding conditional theorem is not false, but its literal-product
holomorphy hypothesis can exclude genuine pole-bearing automorphic data.

A new CayleyHolomorphicContinuation provider carries an actual
regularized function holomorphic on the unit disk, nonzero at the
expansion center, with germ equality to the registered literal
product near w=0 and equality at the right half of the open critical
strip. This does not require the wrong literal value at a pole on
the boundary Re(s)=1. This is a general receiving interface, not a
construction of the actual universal automorphic provider.

## Preservation of the frozen arithmetic statistic

If F and G agree on a neighborhood of zero, their derivatives agree
there, as do the quotients F'/F and G'/G and every iterated derivative
of these quotients at zero. Thus their logarithmic Taylor coefficients
are exactly equal. The frozen prime-Laguerre coefficient identity,
cutoff, tail estimate and AAUR sequence need not change.

The inverse Cayley geometry transfers every standard-L zero in the
right half of the open strip to a zero of the genuine continuation.
The previously compiled logarithmic Taylor obstruction therefore
applies without assuming literal-product holomorphy at removed poles.

The module provides conditional weighted-L2 and AAUR receivers using
the already compiled V4 tail interface and Taylor obstruction. A
subsequent integration with the finite-binomial envelope may replace
ExponentialTail by the prime coefficient identity and absolute moment.
No new custom axiom, weakening of the target, historical axiom
promotion or proof of the remaining universal arithmetic estimate.
Native verification of this continuation candidate remains open.
