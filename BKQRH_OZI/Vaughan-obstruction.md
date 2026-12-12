# Why absolute row bounds cannot prove the full prime estimate

This is a paper argument about the candidate estimates in
[VaughanSums](BKQRH_OZI/Spine/VaughanSums.lean) and
[VaughanEnergy](BKQRH_OZI/Spine/VaughanEnergy.lean).
It makes no assumption about BKQRH. It is separate from the native Lean work checks.

## Statement

Fix positive γ and δ with γ + δ < 1 and take U = ⌊X^γ⌋, V = ⌊X^δ⌋.
There is an irrational α and a sequence of integer cutoffs tending to infinity
such that for every fixed integer d ≥ 1 and Q(x) = α x^d, **both** of the
following quantities tend to infinity along that sequence.

1. The sum of the absolute values of the Type I rows indexed by m, even
   after the two contributions at each m are combined.
2. The Type II upper bound `typeIIBudget`, for every choice of row
   partition, including partitions depending on X.

Both quantities include the normalization 1/X. These conclusions concern
upper bounds. They leave the signed Type I and Type II limits open.

## A single phase for both obstructions

Take q₁ = 3 and r₁ = 1/3. Choose primes qⱼ₊₁ > 2^(qⱼ³) and set

    rⱼ₊₁ = (⌊qⱼ₊₁ rⱼ⌋ + 1) / qⱼ₊₁,      α = lim rⱼ,      Xⱼ = 2^(qⱼ²).

The increments are positive and at most 1/qⱼ₊₁. Each denominator at least
doubles, so the sequence converges with 0 < α − rⱼ ≤ 2/qⱼ₊₁. Since rⱼ
has the form aⱼ/qⱼ, a rational limit with denominator b would have distance
at least 1/(bqⱼ) from each rⱼ. This contradicts the upper bound.

Write X = Xⱼ and q = qⱼ. For every fixed d ≥ 1, with the starting index allowed to depend on d,

    (α − rⱼ) X^d ≤ 2^(1 + d q² − q³) → 0.

For q ∣ m and 1 ≤ mn ≤ X, the number rⱼ(mn)^d is an integer. Thus,
simultaneously for all such pairs and all sufficiently large j,

    Re exp(2πiQ(mn)) ≥ 1/2.

## Type I already fails at one row

Write A(m) = μ(m) 1_{m≤U}, B(n) = Λ(n) 1_{n≤V}, and C = A * B for
Dirichlet convolution. Since q is prime and q ≤ min(U,V) eventually,
A(q) = −1 and C(q) = log q. In the combined Type I row at m = q,
the coefficient is A(q) log n − C(q) = −log(qn). Its sign is constant.
Taking the negative real part of this row gives a lower bound for its
modulus. Restricting to X/(2q) < n ≤ X/q then gives at least

    log(X/2) / (6q) → ∞,

since that interval contains at least X/(3q) integers eventually.

## Type II fails for every partition

Let H(m) = Σ_{V<n≤X/m} Λ(n) exp(2πiQ(mn)) on the active Type II rows.
Cauchy–Schwarz on each block T implies

    √((Σ_{m∈T} τ(m)²) (Σ_{m∈T} |H(m)|²)) ≥ Σ_{m∈T} τ(m)|H(m)|.

Here τ(m) counts the positive divisors of m. Summing and dividing by X
shows that every such budget dominates Σ_m |H(m)|/X. In fact, the
partition into singletons (k(m) = m) gives equality in every displayed
block inequality. Thus the exact minimum over all partitions is

    (1/X) Σ_m τ(m)|H(m)|.

Allowing the partition to depend on the phase cannot lower this minimum.

Put η = (1−γ−δ)/3, L = X^(γ+η) and R = X^(γ+2η). For L ≤ m ≤ R
we have m > U and Y = X/m ≥ X^(δ+η). Hence Y/V tends uniformly to
infinity and these rows are active. By the ordinary prime number theorem
ψ(Y) ≥ 3Y/4 throughout this range for all sufficiently large X, and the
Chebyshev upper bound gives ψ(V) ≤ (log 4 + 4)V ≤ Y/4 there. If also
q ∣ m, the common real-part estimate gives

    |H(m)| ≥ (ψ(Y) − ψ(V))/2 ≥ X/(4m).

Using the integral lower bound on the harmonic sum and L ≥ q, every
partition therefore costs at least

    (1/4) Σ_{L≤m≤R, q∣m} 1/m
      ≥ (1/(4q)) log(R/(L+q))
      ≥ (η log X − log 2)/(4q) → ∞.

The divergence in both calculations uses log X = q² log 2.

The contrast with the original sum is quantitative. At every X ≥ 1 its
normalized modulus is bounded by ψ(X)/X ≤ log 4 + 4. Thus the growth of
the bounds is entirely compatible with a bounded original sum.

## Consequence for the proof

Keep the signed reductions in [main.lean](BKQRH_OZI/main.lean). A
Cauchy–Schwarz estimate by rows can be used on ranges with adequate
oscillation. Near small rational approximations another argument must
preserve cancellation between different m, or work on the original
von Mangoldt sum before splitting it. Irrationality by itself does not
give the needed rate of separation from these rational approximations.
