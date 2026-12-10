# WA07-H — coefficient-weighted pair-complexity normal form

Status: B-Tier structured upper reduction.

## 1. Why maximum row/fibre control is unnecessarily strong

The previous sign-free donor used

  max collision fibre
  + max absolute Schur row.

The quadratic form does not consume those maxima. It consumes each pair P
weighted by its actual coefficient square b_P^2.

Prepared source now defines

  WeightedCollision
    = sum_P b_P^2 * card(collision fibre of P),

  WeightedSchur
    = sum_P b_P^2 * absolute off-diagonal row mass(P),

and

  WeightedPairComplexity
    = WeightedCollision + WeightedSchur.

Source:

  PairWeightedComplexity_uncompiled.lean.

## 2. Finite inequalities

The generic source lemma

  finite_symmetric_kernel_quadratic_le

states that for a finite nonnegative symmetric kernel K,

  sum_(i,j) b_i b_j K_ij
    <= sum_i b_i^2 sum_j K_ij.

Specialization gives prepared theorem bodies

  weightedCollisionEnergyBound:
    ExactCollisionEnergy <= WeightedCollision;

  weightedNonzeroMixingBound:
    |NonzeroMixing| <= WeightedSchur.

Since Wick subtraction is favorable,

  CenteredPairEnergy
    <= WeightedPairComplexity.

No zeta arithmetic enters these inequalities.

## 3. Natural normalization

The ordered-pair coefficient square mass satisfies exactly

  sum_P b_P^2 = V_h^2.

Thus define the coefficient-weighted average pair complexity K_w by

  WeightedPairComplexity <= K_w V_h^2.

This K_w is the actual crowding/mixing factor seen by the canonical H4
wavelet.

It can be small even if a few low-weight pair-sum fibres are exceptionally
crowded. Therefore K_w control is strictly weaker than a maximum-row/fibre
bound of the same size.

## 4. RH-optimized threshold

Montgomery's RH pair-correlation theorem supplies

  V_h << log h/h.

Hence the clean weighted donor

  K_w(Y,h) << h/log^(6+eta) h

for any eta>0 yields

  CenteredPairEnergy
    << 1/[h log^(4+eta)h],

and shell Dini cost

  << 1/log^(1+eta/4)h.

The dyadic sum is a convergent tail.

The exact fixed-log borderline representative is

  K_w(Y,h)
    << h/[log^6 h (log log h)^4].

## 5. Relation to additive energy

This formulation is significantly closer to the Gafni--Tao zero additive
energy than the maximum-row formulation.

Global additive energy is itself a weighted/global quadruple statistic; it
can naturally bound sums over P,Q but not the maximum collision fibre or
maximum Schur row.

However, the currently published unsigned estimates still lose the center
phase and do not provide the required six-log weighted-complexity saving.

Thus this normal form improves compatibility with the literature without
claiming closure.

## 6. Current hierarchy

Semantic minimum:

  CriticalHighShellExactPairDiniLaw.

Structured signed decomposition:

  exact-collision Dini + nonzero-mixing Dini.

Structured sign-free weighted donor:

  CriticalHighShellWeightedPairComplexityRHLogSaving.

Stronger sign-free uniform donor:

  CriticalHighShellPairComplexityRHLogSaving.

Still stronger:

  sublinear-power maximum pair complexity;
  pair-sum Sidon rigidity + absolute mixing bounds.

## 7. Research interpretation

The most concrete sign-free question is now not

  'Are all pair-sum fibres uniformly sparse?'

but

  'Is the additive crowding/mixing small on average with respect to the
   canonical reciprocal-zero wavelet weights?'

That is a materially weaker and more natural analytic-number-theory target.

## 8. Evidence boundary

The finite symmetric-kernel reduction has prepared theorem bodies.
The RH multiplicity-square theorem is classical theorem-port support.
The weighted six-log saving remains unproved for actual zeta zeros.
No Montgomery closure or native Lean pass is claimed.
