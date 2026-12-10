# WA07-F — sparse power-core donor

Status: B-Tier analytical donor derivation.

## 1. Structured specialization of the sparse budget

Let T be the face height. Fix a real exponent

  0 < a < 1

and one finite Fourier budget M>=1.

Use the sparse budget

  B_gamma = M   for gamma <= T^a,
  B_gamma = 0   for gamma > T^a.

Thus arithmetic relation control is required only among zeros below T^a.
Every higher zero is omitted from the Chen relation box and paid
deterministically.

## 2. Reciprocal-mass loss

The classical reciprocal-zero mass has leading term

  A(V) ~ (log V)^2/(2*pi).

Hence

  A(T^a) ~ a^2 (log T)^2/(2*pi),

and the omitted mass between T^a and the full face scale is

  ~ (1-a^2) (log T)^2/(2*pi).

The deterministic omitted-coordinate defect is at most twice this mass.

Therefore, for every requested normalized face tolerance epsilon>0, one can
first choose a<1 sufficiently close to one so that

  2 [A(T)-A(T^a)] <= (epsilon/4) (log T)^2

eventually.

The existing Fejer taper and thin-core truncation only improve this estimate
up to lower-order terms.

## 3. Fixed active-coordinate Fourier budget

On the retained power core choose one fixed M=M(epsilon) large enough that

  faceChenFixedBudgetError(M) * A(T^a)
    <= (epsilon/4) (log T)^2.

Since

  faceChenFixedBudgetError(M)=O(M^(-2)),

M depends only on epsilon and not on T.

## 4. Entropy becomes subpower in the full height

The number of retained coordinates is

  N(T^a)=O(T^a log T).

For the bounded-independent specialization, Gonek--Montgomery Theorem 5.1
does not charge a Cartesian Fourier entropy factor at all. The retained
dimension may therefore be large without producing M^(N(T^a)) localization
loss.

The only finite-Fourier cost is the weighted quadratic approximation
O(M^(-2)) times retained mass.

## 5. Remaining arithmetic requirement

Only the active power-core zero ordinates enter the small-divisor problem.

A sufficient bounded-compatible gap law is:

  for the selected a,M,r and cofinally large T,

  * there is no nonzero exact relation with |k_gamma|<=M among
    gamma<=T^a;
  * every nonzero such form has gap Delta(T)>0;
  *

      Y_face(r,T) * Delta(T) -> infinity.

Then the dimension-free Gonek--Montgomery receiver closes the retained
positive face.

A convenient sufficient quantitative form remains

  Delta(T) >= exp(-T^q)

with

  q < 1 + 1/(r+1),

because the face block has logarithm T^(1+1/(r+1)).

## 6. Strength comparison

This power-core law is much weaker than full Lamzouri ELI:

  full ELI:
    all zeros <= T,
    coefficients up to N(T),
    prescribed exponential gap;

  sparse power-core route:
    zeros only <= T^a,
    one fixed coefficient budget M(epsilon),
    only target-compatible exact relations required,
    only enough gap to beat the critical face block.

It is stronger than the completely optimized sparse scalar law because it
forces the retained coordinates to be an initial power-height segment and
uses a common M. It is therefore a convenient structured donor, not the
semantic minimum.

## 7. Donor chain

  sparse power-core bounded-compatible gap
    + classical reciprocal-mass asymptotic
    + sparse Chen theorem-port
    -> CanonicalFaceCoreSparseScalarCostLaw
    -> cofinal-height positive-face recurrence
    -> WA02 and WA03.

## 8. Evidence boundary

The bounded-compatible small-divisor statement for actual zeta-zero
ordinates remains open. This document only derives a substantially weaker
sufficient arithmetic target from the sparse WA07 face normal form.
