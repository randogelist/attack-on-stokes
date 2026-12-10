# WA07-H — RH pair-correlation square-mass sharpening

Status: classical theorem-port reduction under the already-fixed RH hypothesis.

## 1. Montgomery multiplicity-square theorem

Let m_gamma denote the analytic multiplicity of the zeta zero at
1/2+i gamma. Montgomery's pair-correlation theorem under RH yields

  sum_(0<gamma<=T, distinct ordinates) m_gamma^2
    <= (4/3+o(1)) N(T)
    << T log T.

This is the same second-multiplicity estimate used in Montgomery's classical
deduction that at least two thirds of the zeros are simple.

The exact constant is irrelevant for WA07; only O(T log T) is needed.

External calibration:

  H. L. Montgomery, The pair correlation of zeros of the zeta function
  (1973);

  modern expositions record N*(T)<= (4/3+o(1))N(T) under RH.

## 2. Immediate H4 square-mass consequence

The actual canonical fourth-wavelet packet has one coordinate for each
DISTINCT ordinate and coefficient

  a_gamma = m_gamma b_h(gamma).

`BandlimitedWavelet_uncompiled.lean` now prepares the theorem body

  upperFourthGroupedCoefficientIdentity

and already proves the uniform base-factor estimate

  |b_h(gamma)| <= 20/(1+h)

for every packet ordinate 0<gamma<=2h.

Therefore

  V_h
    = sum_(gamma<=2h) m_gamma^2 |b_h(gamma)|^2
    << h^(-2) sum_(gamma<=2h) m_gamma^2
    << h^(-2) * h log h
    << log h/h.

No unit-bin decomposition is required.

## 3. New support law

Prepared source:

  RHPairCorrelationSquareMass_uncompiled.lean.

It defines

  RHPairCorrelationMultiplicitySquarePort(hRH)

for the literal Mathlib RH zero carrier, and the sharpened receiver support

  CriticalHighShellRHPairCorrelationSquareMassLaw:

    V_h <= C logWeight(h)/(1+h).

It also proves that this sharpened law implies the older coarse support

  CriticalHighShellSquareMassLaw:

    V_h <= C logWeight(h)^2/(1+h).

Thus every historical receiver remains valid.

## 4. Research classification

This is NOT a new WA07 research assumption.

The capstone already fixes literal RH. Montgomery's pair-correlation theorem
is a proved theorem conditional on RH, so this belongs to the theorem-port
support layer exactly like the classical Riemann--von Mangoldt inputs.

The remaining package obligation is a literal formal port of the
multiplicity-square theorem plus the finite packet reindexing.

## 5. Effect on sign-free pair-complexity donors

Suppose finite algebra gives

  max(0,E_pair) <= C_pair V_h^2.

With V_h << log h/h,

  [h max(0,E_pair)]^(1/4)
    << [C_pair log^2 h/h]^(1/4).

If

  C_pair << h/log^(6+eta) h,

then shell cost is

  << 1/log^(1+eta/4) h,

whose dyadic sum is a convergent tail.

So the clean sign-free threshold improves from

  h/log^(8+eta) h

to

  h/log^(6+eta) h.

At the exact fixed-log borderline,

  C_pair << h/[log^6 h (log log h)^4]

gives shell cost

  << 1/[log h log log h],

whose dyadic sum is O(log H)=o((log H)^2).

## 6. Importance

This isolates the remaining sign-free gap more accurately:

  * zero multiplicities are no longer responsible for two of the missing
    logarithmic powers;

  * the unresolved loss belongs to pair-sum collision/mixing geometry.

Thus the upper WA07 problem becomes closer to a genuine additive-correlation
problem for DISTINCT zero ordinates rather than an artefact of grouped
multiplicity.

## 7. Evidence boundary

The literature theorem is known under RH. The exact Lean port and the
`RHPairCorrelationToHighShellSquareMassBridge` remain prepared/uncompiled.
No Montgomery closure or evidence promotion is claimed.
