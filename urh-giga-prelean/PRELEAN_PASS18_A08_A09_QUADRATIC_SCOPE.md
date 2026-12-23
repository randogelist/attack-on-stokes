# O02 PreLean pass 18 — existing A08/A09 closes the quadratic primeError subroute

## 1. CORRECTION: the reverse archimedean estimate is not needed for the quadratic subroute

The current source already contains:

- `RHRed.AHVRQuick.A10`: exact orbit/remainder identity;
- `RHRed.AHVRQuick.A08`: `D.m * D.remainder ≤ D.logB^2 * D.budget`;
- `RHRed.AHVRQuick.reduced_A08`: the normalized `Cut D` estimate;
- `RHRed.AHVRQuick.A09`: for every parameter P and admissible ε,
  `∀ᶠ x, primeError P.d P.N₀ x ≤ x^(8ε + 1/2 - 1)`.

A08 is proved from `RHRed.Twist.star` and `singletonSupply`; A09 applies
`eventual_of_selected` to the normalized A08 estimate. These declarations
do not take `CX_GIGA_GP` as a premise.

Therefore the previously proposed reverse archimedean/product-formula
estimate from the fixed-scalar CX certificate is not needed to obtain
the existing quadratic-character primeError bound. The compact project
already supplies that subroute independently.

## 2. What the primeError bound actually covers

`primeError(d,M,x)` is built from

    lambdaClass(d,M,n) = residueClass(M,1,n) * (1 - chiK(d,n),)

so its zero-detection family consists of Dirichlet twists by the quadratic
character `(·/d)` against characters modulo M. `isPolar_primeError`
records the corresponding difference of zero orders.

Thus A09 can be reused for the corresponding primitive Dirichlet family
after the exact conductor, primitive-character, completion and Euler
factor bookkeeping. It is not a prime-error theorem for an arbitrary
finite Galois extension.

## 3. Exact O02 receiver scope

`O02Chebotarev.GaloisContinuations` quantifies over every finite Galois
number field K. The frozen receiver

    galois_grh_of_O02

consumes `CX_PNT_SPLIT_FOURTH T` on a genuinely cofinal tower. The tower
must cover arbitrary finite Galois fields, including nonabelian groups.

The current GIGA `Parameters/Data` source carries a quadratic character
`chiK(d,·)` and a cyclotomic extension of its imaginary-quadratic base.
Composita with arbitrary K make a cofinal tower, but the quadratic
character only records the restriction of Frobenius to the quadratic
subfield. It does not determine the identity class in the nonabelian
factor or the full permutation fixed-point count.

Consequently A09 does not construct `FieldFourth K a` for arbitrary
nonabelian K. The common-compositum tower does not change this fact.

## 4. Corrected route priority

Do not continue trying to derive a reverse bound for `gpPplus` merely
to reproduce A09. That would duplicate an existing endpoint.

The remaining O02 task is now precisely the all-Galois extension:

    CX_GIGA_GP(Wstar)
      -> full Dedekind fieldLambda(K,n) readout
      -> FieldFourth(K,a)

for cofinally many stages of a tower covering every finite Galois K.

Two possible ways forward:

1. Generalize the GIGA arithmetic data from one quadratic character to
   the full permutation character of an arbitrary finite Galois action,
   retaining the exact fixed-scalar CX quantifiers and local norm budget.
2. Prove a field-independent analytic transfer from the existing
   quadratic/Dirichlet family to the full Dedekind Euler row, with exact
   coefficient identities and an O(N^a), a>1/2, error. No such transfer
   was found in the inspected source.

The first is structurally honest but requires a genuinely broader
arithmetic construction. The second is shorter only if an exact
representation-theoretic identity exists; it cannot be assumed.

## 5. Source/evidence boundary

- `AHVRQuick/main.lean`: A08/A09/A10 source-read.
- `RadialOrbit.remainder_eq`: exact primeError decomposition source-read.
- `URHO02Chebotarev/main.lean`: all-finite-Galois receiver scope source-read.
- `CX_GIGA_GP.lean`: fixed-scalar quantifier and quadratic Data source-read.
- Quadratic/Dirichlet primeError subroute: existing endpoint, independent
  of CX_GIGA_GP.
- GIGA-to-arbitrary-Galois `FieldFourth`: remains WX/O02.
- No new Lean build, worker result, or kernel verification.
- No O02 or URH proof promotion.