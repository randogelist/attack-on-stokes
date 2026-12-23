# O02 PreLean pass 16 — exact kernel comparison and Riesz obstruction

## 1. Frozen O02 Riesz kernel

The source `URHSplitPNT/Spine/PrimeSums.lean` defines

    riesz(v,N) = Σ_{n<N} (1 - n/N) v(n).

Thus `FieldFourth K a` requires a lower bound of order N/2 for the
first Riesz mean of the un-divided Dedekind logarithmic coefficients
`fieldLambda K n` at N=m^4.

## 2. Exact kernel in the GIGA quadratic primeSum

By `New.Data.AdmissibleData.primeSum`, the summand is

    A_d(n) * (y/n - w)^+,

where `A_d(n)=Λ(n)(1-χ_d(n))` and `w` is the nominal weight at the
translated infinite place.

The only nonzero transition between the two nominal weights is

    y = a/x,  w = a/x₁,  N₀ = x₁/x > 1.

Then, exactly (with the strict cutoff inherited from the positive part),

    (y/n - w)^+
      = (a/x) * (1/n - 1/N₀)^+
      = (a/x)/N₀ * (1 - n/N₀)^+ / n.

Consequently the corresponding primeSum is

    (a/x)/N₀ * Σ_{n<N₀} (1 - n/N₀) * A_d(n)/n.

This is a first Riesz kernel applied to the divided coefficient sequence
`A_d(n)/n`, multiplied by a scale factor. It is not the O02 Riesz mean
of `A_d(n)`.

## 3. Exact discrete difference identity

Define

    H(N) = Σ_{n<N} (1 - n/N) * A(n)/n,
    F(N) = N*H(N) = Σ_{n<N} A(n)*(N/n - 1).

Then finite rearrangement gives

    F(N+1) - F(N) = Σ_{n≤N} A(n)/n,
    [F(N+1)-F(N)] - [F(N)-F(N-1)] = A(N)/N.

These are exact identities for every sequence A and integer N≥1.
They show that the divided Riesz transform contains the coefficients,
but recovering them requires two scale differences.

Crucially, a one-sided upper or lower bound for H(N) does not give a
two-sided estimate for its second differences. Even a pointwise error
bound for H can be amplified by differencing. Therefore this identity
alone cannot establish the O02 Riesz lower bound.

## 4. Corrected analytic target

To use the quadratic GIGA readout, one must prove a scale-uniform
two-sided approximation of H(N) by an explicit main term with an error
whose second differences are controlled at the required scale. An
alternative is to prove a direct weighted-sum identity expressing

    Σ_{n<N} (1 - n/N) * A_d(n)

as a positive combination of GIGA primeSum values at nearby scales,
with a remainder O(N^a), a>1/2. No such identity has been identified
in the inspected source.

The fixed-scalar CX certificate currently gives exact algebraic
divisibility and local/archimedean norm inequalities. The source identity
`gp_forced_arch` connects one archimedean scalar to the divided quadratic
primeSum. It does not itself provide the required two-sided scale
approximation or the Riesz lower bound.

## 5. Dedekind coefficient sign check

For an unramified prime p in the quadratic field K_d,

    A_d(p^e) = log(p)*(1-χ_d(p)^e),
    Λ_{K_d}(p^e) = log(p)*(1+χ_d(p)^e).

Thus

    Λ_{K_d}(n) = 2Λ(n) - A_d(n).

To obtain a lower bound for the Dedekind Riesz mean, one needs a lower
bound for the rational von Mangoldt Riesz mean and an upper bound for
the anti-invariant Riesz mean, with compatible errors. A bound on the
divided anti-invariant transform is not yet either of those estimates.

## 6. All-Galois obstruction remains independent

The GIGA data carry a quadratic character and a cyclotomic extension
of its quadratic CM field. The O02 tower must be cofinal among arbitrary
finite Galois number fields. For a general Galois field K, the Dedekind
Euler coefficient depends on the fixed-point count of the full Frobenius
element in the permutation action. It is not determined by one quadratic
character.

Therefore even a completed quadratic `FieldFourth` argument would not
close O02 for the frozen universal tower. A further theorem must either
generalize the GIGA readout to the full permutation character or derive
the all-Galois field row from the quadratic family with a proved exact
coefficient identity and error. No such theorem is present in the
inspected source.

## 7. Next work order

1. Prove the exact finite `primeSum` kernel formula for each thick-to-thin
   place transition, including the finite cutoff and transition count.
2. Search the existing GIGA prime-error / `primeError_eq_sum` machinery
   for a two-sided estimate on the same transform, not just a one-sided
   local norm bound.
3. Determine whether varying the admissible data lets the ratio N₀=x₁/x
   range over all large integers while preserving the same scalar and
   constants required for differencing.
4. If not, stop the quadratic route at its exact conditional endpoint
   and investigate a full Frobenius/permutation-character extension.
5. Keep `FieldFourth` as the O02 receiver; do not replace the required
   all-Galois quantifiers by quadratic-field estimates.

## Evidence

- `URHSplitPNT/Spine/PrimeSums.lean`: Riesz kernel source-read.
- `New.Data.AdmissibleData.lean`: nominalWeight and primeSum definitions read.
- `New.Columns.SizeEstimates.lean`: primeSum-to-localAsk identity read.
- `GIGAGP_E01/Spine/TightLift.lean`: gp_forced_arch identity read.
- Exact divided-kernel and discrete-difference identities derived.
- Two-sided scale estimate, rational companion estimate and nonabelian
  Frobenius generalization remain open.
- No Lean build, worker result, or O02 proof promotion.