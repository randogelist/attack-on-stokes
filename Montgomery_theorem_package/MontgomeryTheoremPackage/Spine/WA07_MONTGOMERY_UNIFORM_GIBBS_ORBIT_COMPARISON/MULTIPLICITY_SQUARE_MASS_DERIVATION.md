# WA07-H4 — multiplicity-aware square-mass derivation

Status: B-Tier classical/theorem-port derivation.

## 1. Correct grouped coefficient

The actual WA07 packet has one coordinate for each DISTINCT ordinate gamma.
Analytic multiplicity m_gamma is absorbed into that coefficient:

  a_gamma = m_gamma b_h(gamma),

where

  b_h(gamma)
    = -2 w(gamma/h)/gamma

and w(v)=m(v/2)-m(v) is the explicit bandlimited wavelet multiplier.

Therefore the actual square mass is

  V_h = sum_gamma m_gamma^2 |b_h(gamma)|^2.

It is incorrect to count distinct ordinates and then use the multiplicity-free
O(1/h) bound directly on a_gamma.

## 2. Base-factor bounds

The explicit spline profile gives

  |w(v)| <= 5 v^2,   0<=v<=1,

and

  |w(v)| <= 1,       1<=v<=2.

Hence

  |b_h(gamma)| <= 10 gamma/h^2,    0<gamma<=h,

and

  |b_h(gamma)| <= 2/h,             h<gamma<=2h.

## 3. Unit-shell multiplicity square

The classical zero-count support supplies, for every large unit shell,

  sum_{u<gamma<=u+1} m_gamma
    <= C(1+log u).

Since m_gamma>=0,

  sum_{u<gamma<=u+1} m_gamma^2
    <= (sum m_gamma)^2
    <= C^2(1+log u)^2.

This is exactly the estimate needed after multiplicities are grouped.

## 4. Low-frequency contribution

For integer unit bins u<=h,

  sum_{u<gamma<=u+1} m_gamma^2 |b_h(gamma)|^2
    << ((u+1)^2/h^4) (1+log(u+2))^2.

Summing gives

  V_low
    << h^(-4) sum_{u<=h} (u+1)^2 log^2(u+2)
    << log^2(2h)/h.

The finitely many bins below the classical threshold are absorbed into the
constant.

## 5. High-frequency contribution

For h<gamma<=2h,

  |b_h(gamma)|^2 <= 4/h^2.

There are O(h) unit bins and each has multiplicity-square mass O(log^2 h).
Therefore

  V_high << h * log^2(2h)/h^2
         << log^2(2h)/h.

## 6. Result

Combining the two ranges,

  V_h << log^2(2h)/h.

This is precisely `CriticalHighShellSquareMassLaw` up to the harmless
`1+h` and protected logarithmic regularizations.

Thus the corrected classical route is

  CriticalZeroCountSupport.unit_shell_upper
    -> multiplicity-square unit bins
    -> CriticalZeroSupportToHighShellSquareMass
    -> Wick absorption / H4 receivers.

## 7. Evidence boundary

The derivation is classical and contains no Montgomery research hypothesis.
The literal Lean binning proof is still a theorem-port/support task.
All active reduced capstones now carry
`CriticalZeroSupportToHighShellSquareMass` explicitly instead of claiming it
from distinct-coordinate counting.
