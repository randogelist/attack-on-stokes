# WA07-H4 — reduction to nonzero pair-sum mixing using the face donor

Status: B-Tier cross-sector reduction.

## 1. Exact pair-sum collision

For the fixed-fourth wavelet let

  Lambda_(i,j)=gamma_i+gamma_j.

The exact-collision part of the pair Gram energy is the contribution from

  Lambda_(i,j)=Lambda_(k,l).

If the unordered pairs {i,j} and {k,l} differ, this equality gives a nonzero
integer relation among zero ordinates with coefficients in {-2,-1,0,1,2}.

## 2. Face logarithmic LI already excludes these relations

`CanonicalFaceKroneckerLogarithmicLI` requires a positive lower bound for all
nonzero integer relations with coefficient cutoff

  M(T,eta)=ceil(eta^(-1) log((N(T)+2)/eta)).

For any fixed eta in (0,1/2), M(T,eta)>=2 once T is large (indeed for the
convenient eta=1/4 this is immediate after a harmless finite base).

Therefore, after embedding the upper shell zero carrier into a sufficiently
high face carrier, the face donor implies

  gamma_i+gamma_j=gamma_k+gamma_l
    => {i,j}={k,l} as multisets.

This is `KroneckerFaceLIToUpperPairSumRigidity` in source.

## 3. Exact collisions are then Wick-only

Under pair-sum rigidity, the exact collision energy is

  2 V^2 - sum_i a_i^4

where

  V=sum_i a_i^2.

Thus it is at most

  2 V^2,

which is exactly the safe complex Wick upper model used by the current H4
receiver.

After subtracting the Wick upper model, the exact-frequency contribution is
nonpositive and therefore favorable.

The source target is `PairSumRigidExactCollisionBound`.

## 4. Only nonzero frequencies remain

Define

  Mixing(Y,h)

as the pair-sum Gram sum restricted to

  Lambda_P != Lambda_Q.

Then

  centered pair energy
    <= Mixing(Y,h)

once pair rigidity is available.

The resulting narrow research law is

  CriticalHighShellNonzeroPairMixingFlexibleLaw:

    exists eta>0:
      Mixing(Y,h)
        <= C/[h log^(4+eta)(2h)]

uniformly on the active fixed-fourth wavelet grid.

## 5. Strongest combined WA07 route

The common face donor now does double duty:

  CanonicalFaceKroneckerLogarithmicLI
    -> positive-face phase recurrence

and theoremically

  CanonicalFaceKroneckerLogarithmicLI
    -> exact pair-sum rigidity
    -> exact H4 collision <= Wick.

Thus the strongest combined research frontier becomes

  FACE:
    logarithmic-coefficient zero small-divisor law;

  UPPER:
    nonzero pair-sum mixing log reserve.

This is strictly narrower than treating the whole centered pair-sum energy as
an independent upper input.

## 6. What the face donor does NOT solve

The small-divisor lower bound is exponentially tiny:

  |Delta| >= exp(-T^(1+epsilon_r)).

That is enough to rule out exact relations but far too weak to control the
finite-cell kernel sinc(2 Delta) at the upper H4 scales.

So the genuinely nonzero near-relation cloud remains the hard upper problem.

## 7. Source map

  FaceKroneckerLogarithmicLI_uncompiled.lean
  PairSumRigidity_uncompiled.lean
  HighShellPairSumEnergy_uncompiled.lean
  KernelIdentity_uncompiled.lean.

## 8. Evidence boundary

The exact carrier embedding and finite collision combinatorics are prepared
as theoremic bridge targets but are not native-verified in this batch.
No new Montgomery closure is claimed.
