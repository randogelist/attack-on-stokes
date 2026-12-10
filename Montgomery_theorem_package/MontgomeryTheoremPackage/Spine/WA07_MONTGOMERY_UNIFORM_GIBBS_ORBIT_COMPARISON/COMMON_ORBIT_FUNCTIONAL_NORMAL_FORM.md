# WA07 — common critical orbit-functional normal form

Status: B-Tier structural consolidation.

## 1. Generic finite Fourier test

`OrbitFunctionalCore_uncompiled.lean` defines a finite torus Fourier test

  F(theta)=sum_j c_j exp(i m_j dot theta)

on the coordinates of a finite actual-zero packet.

Along the actual one-parameter orbit theta(t)=gamma*t, its block average is

  A_I(F)=sum_j c_j K_I(m_j dot gamma),

where

  K_I(omega)=|I|^(-1) integral_I exp(i omega t) dt.

The full product-torus average is the genuine zero-mode term

  A_tor(F)=sum_(m_j=0) c_j.

Thus

  A_I(F)-A_tor(F)
    = sum_j c_j [K_I(m_j dot gamma)-1_(m_j=0)].

`OrbitFunctionalKernel_uncompiled.lean` gives the exact kernel

  K_[a,b](omega)
    = exp(i omega(a+b)/2) sinc(omega(b-a)/2).

## 2. Exact and near relations are one object

If m is a nonzero exact integer relation, then

  m dot gamma = 0,
  K_I(m dot gamma)=1,

while the full-torus reference still gives zero because m is not the genuine
zero mode.

If m is only a near relation, the same term is controlled by the sinc kernel.

Therefore the former split

  exact relation loss + finite-block mixing loss

is not fundamental. Both are entries of the same Fourier discrepancy sum.

## 3. Upper H4 specialization

`UpperOrbitFunctional_uncompiled.lean` constructs the exact test with modes

  e_i+e_j-e_k-e_l

and coefficients

  a_i a_j a_k a_l.

Its actual block average is the complex pair-sum Gram fourth energy. Its
full-torus average is the exact independent-phase fourth moment.

Thus the upper connected-fourth problem is literally

  Re[A_I(F_H4)-A_tor(F_H4)]
    <= C/[h log^(4+eta)(2h)]

for some eta>0.

This is `CriticalHighShellOrbitFunctionalFlexibleLaw`.

The existing safe Wick subtraction 2V^2 differs from the exact torus fourth
only by a nonnegative diagonal correction. That correction is finite and
smaller than the H4 target after the coefficient-fourth estimate, so the two
normal forms are theoremically interchangeable after a small bridge.

## 4. Positive-face specialization

For the face sector, use only the stretched-log core

  gamma <= U=T exp(-sqrt(log T)).

A finite trigonometric phase-box localizer centered at

  (-pi/2,...,-pi/2)

has Fourier modes with

  |m_i| <= Q(T),

where the project now takes the safe logarithmic cutoff Q(T)=O(log T).

The full-torus average of the localizer is explicit and positive. If no orbit
point enters the target phase box, its block average violates the required
lower comparison.

The direct quantitative-Kronecker proof is therefore exactly a bound on the
same generic discrepancy sum

  sum_(m != 0) c_m K_I(m dot gamma).

The core small-divisor law controls the denominators; the Fourier entropy
controls the number/weight of modes; the stretched-log tail is theoremically
negligible.

## 5. Optimized semantic root

The narrow semantic description of WA07 is therefore

  WA07_MONTGOMERY_UNIFORM_CRITICAL_ORBIT_FUNCTIONAL_COMPARISON.

The historical source/folder name

  WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

is retained for compatibility.

The optimized root is not the conjunction of two Montgomery conclusions. It
is one orbit-vs-full-torus Fourier discrepancy principle applied to two
canonical finite test families:

  upperFourthWavelet;
  positiveFaceCoreBox.

## 6. Current donor manifestations

The one semantic root is attacked from two arithmetic directions:

Upper test:

  MASTER_SIGNED_CONNECTED_FOURTH_AGGREGATE
    -> upper orbit-functional discrepancy.

Face test:

  CanonicalFaceCoreLogarithmicLI
    -> quantitative Kronecker
    -> face orbit-functional discrepancy / phase hit.

These are donor mechanisms for different test constructors, not independent
capstone assumptions.

## 7. Remaining common-core formal work

OF01  Prove `UpperOrbitTestBlockIdentity`.

OF02  Prove the exact torus fourth/Wick formula and absorb the diagonal.

OF03  Construct a finite Fourier phase-box minorant/localizer on the core
      coordinate torus.

OF04  Port a quantitative torus-box discrepancy theorem with explicit mode
      cutoff and small-divisor dependence.

OF05  Assemble the canonical mixed critical-orbit-functional family.

After OF01--OF05, the historical Gibbs endpoint can become a compatibility
corollary/interface rather than the semantic definition of WA07.

## 8. Evidence boundary

This consolidation proves no new zeta correlation or small-divisor estimate.
It identifies one mathematical operator that contains both remaining WA07
manifestations and prevents artificial duplication of the research frontier.
