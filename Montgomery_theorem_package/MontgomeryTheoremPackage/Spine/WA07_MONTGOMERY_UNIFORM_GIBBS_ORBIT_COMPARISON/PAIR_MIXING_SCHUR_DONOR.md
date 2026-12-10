# WA07-H — sign-free pair-sum Schur donor

Status: B-Tier structured sufficient donor / literature calibration.

## 1. Off-diagonal row functional

For one ordered pair P define

  L_P(Y,h)
    = sum_(Q: Lambda_Q != Lambda_P)
        |Re K_Y(Lambda_P-Lambda_Q)|,

and

  L(Y,h)=max_P L_P(Y,h).

Prepared source:

  PairMixingSchur_uncompiled.lean

defines these as `upperFourthNonzeroKernelRowMass` and
`upperFourthNonzeroSchurRow`.

The finite Schur estimate target is

  |Mixing(Y,h)| <= L(Y,h) V_h^2,

where V_h is the pair-coefficient square mass.

This estimate uses no center-phase cancellation. It is an intentionally
strong sign-free alternative to the semantic signed-mixing Dini law.

## 2. Dini consequence

With the classical square-mass estimate

  V_h << log^2(2h)/h,

one obtains

  mixing Dini cost
    << L(Y,h)^(1/4) log(2h)/h^(1/4).

Thus a clean sufficient donor is

  L(Y,h) << h^(1-delta)

for any fixed delta>0. Its dyadic sum is

  << H^(-delta/4)(log H+O_delta(1))
  = o((log H)^2).

This is `CriticalHighShellNonzeroSchurPowerSaving`.

## 3. What classical zero counting gives

Classical unit zero counting alone is much weaker.

For a fixed pair sum Lambda_P and a unit interval of candidate pair sums,
choose the first zero ordinate freely. There are O(h log h) possibilities
up to height O(h); the second ordinate is then constrained to one unit
interval, containing O(log h) multiplicity mass.

So a crude uniform local pair-count is only

  O(h log^2 h).

Since |sinc(2 Delta)| << min(1,1/|Delta|), summing dyadic/unit distance
bins gives at best a Schur row of schematic size

  L(Y,h) << h log^3 h,

far above the required h^(1-delta).

Therefore ordinary Riemann--von Mangoldt counting does NOT close this donor.

## 4. Why global zero additive energy is insufficient

Gafni--Tao's zero additive energy

  N*(1/2,T)

controls the TOTAL number of quadruples satisfying

  |gamma_1+gamma_2-gamma_3-gamma_4| <= 1.

That is an average/global pair-sum crowding statistic. It does not bound the
maximum fibre

  max_P #{Q: |Lambda_Q-Lambda_P|<=1},

nor the maximum Schur row L(Y,h). A small number of exceptionally crowded
pair-sum fibres can be consistent with a global energy estimate.

Consequently current additive-energy bounds cannot simply be substituted for
`CriticalHighShellNonzeroSchurPowerSaving`.

## 5. Relation to the signed research leaf

The semantic nonzero-mixing law is strictly weaker because negative/oscillatory
contributions are favorable. The Schur donor discards all signs and center
phases.

Hierarchy:

  sublinear Schur row
    -> nonzero-mixing Dini
    -> exact pair-Dini (with an exact-collision donor).

No reverse implication is claimed.

## 6. Potential number-theoretic donor

A useful theorem would be a UNIFORM local pair-sum crowding estimate, for
example

  sup_s #{(gamma_i,gamma_j):
          h-band conditions,
          |gamma_i+gamma_j-s|<=1}
    << h^(1-delta)

or a weighted analogue strong enough to imply the same Schur row bound.

This is materially different from global additive energy and from ordinary
pair correlation of individual zeros.

## 7. Evidence boundary

The Schur functional is a structured sufficient route only. No such sublinear
uniform pair-sum crowding theorem is currently known from the literature
checked for this project. The active semantic upper leaf remains the signed
exact pair-Dini law.
