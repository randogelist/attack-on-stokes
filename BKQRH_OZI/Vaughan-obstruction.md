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

Write X = Xⱼ and q = qⱼ. For every fixed d ≥ 1,

    (α − rⱼ) X^d ≤ 2^(1 + d q² − q³) → 0.

For q ∣ m and 1 ≤ mn ≤ X, the number rⱼ(mn)^d is an integer. Thus,
simultaneously for all such pairs and all sufficiently large j,

    Re exp(2πiQ(mn)) ≥ 1/2.

## Type I already fails at one row

Write A(m) = μ(m) 1_{m≤U}, B(n) = Λ(n) 1_{n≤V}, and C = A * B for
Dirichlet convolution. Since q is prime and q ≤ min(U,V) eventually,
A(q) = −1 and C(q) = log q. In the combined Type I row at m = q,
the coefficient is A(q) log n − C(q) = −log(qn). Its sign is constant.
The negative real part of this row is a lower bound for its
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

The original normalized sum has modulus at most ψ(X)/X ≤ log 4 + 4 for every X ≥ 1.

## A refinement with cancellation at the very same cutoffs

One can arrange that the original normalized von Mangoldt sum tends to
zero while both absolute bounds diverge. This refinement changes the
recursive choice of the cutoffs and denominators. It uses only the
fixed-modulus prime number theorem in arithmetic progressions and
elementary differencing over a prime field.

After q = qⱼ and rⱼ = a/q are fixed, choose an integer X = Xⱼ ≥ 2^(q²),
larger than the previous cutoff, so that for every 1 ≤ b < q,

    |X⁻¹ Σ_{n≤X, n≡b mod q} Λ(n) − 1/(q−1)| ≤ 1/q²,
    X⁻¹ Σ_{n≤X, q∣n} Λ(n) ≤ 1/q.

The first line is available simultaneously for this finite set by the
fixed-modulus theorem, with prime powers contributing o(X). For the
second line only powers of q contribute, of total weight ≤ log X.
Now choose a prime qⱼ₊₁ > Xⱼ^q and define rⱼ₊₁ by the same rounding
rule. The previous arguments remain valid since log X ≥ q² log 2 and
(α − rⱼ) X^d ≤ 2 X^(d−q) → 0. The approximants stay strictly between
0 and 1 by the initial value and the bound on the total increments,
so q does not divide a.

The replacement of α by a/q in the original normalized sum costs at most

    2π |α − a/q| X^d ψ(X)/X → 0.

Write e(t) = exp(2πit). Grouping the rational phase by residues changes
the normalized sum by at most 2/q from

    (q−1)⁻¹ Σ_{b=1}^{q−1} e(a b^d / q).

This last expression tends to zero for each fixed d. Indeed, for q > d
let Dᵢ(q) be the maximum modulus of the normalized complete average
q⁻¹ Σ_{x mod q} e(P(x)/q) over polynomials of exact degree i over the
field of q elements. Then D₁(q) = 0 by the geometric series. Squaring the
modulus and grouping by the difference h of the two arguments gives

    Dᵢ(q)² ≤ 1/q + (1 − 1/q) D_{i−1}(q),      2 ≤ i ≤ d.

The h = 0 term is 1 before averaging. For h ≠ 0 the difference
P(x+h) − P(x) has degree exactly i−1 because its leading coefficient is
i h times the leading coefficient of P. Induction gives D_d(q) → 0.
Removing zero and renormalizing costs at most 2/q. This proves the
claimed cancellation on the selected subsequence. Neither the choice
of α nor the freedom to select the cutoffs is available for the full
prime theorem needed in the OZI proof.

## Consequence for the proof

Keep the signed reductions in [main.lean](BKQRH_OZI/main.lean). A
Cauchy–Schwarz estimate by rows can be used on ranges with adequate
oscillation. Near small rational approximations another argument must
preserve cancellation between different m, or work on the original
von Mangoldt sum before splitting it. Irrationality by itself does not
give the needed rate of separation from these rational approximations.

### A signed estimate for nearby rational phases

For any positive integer q, let P be an integer polynomial and let β be
continuously differentiable on [0,X], with X ≥ 1. Put Q = P/q + β. Define

    w_b = 1/φ(q) if gcd(b,q) = 1 and 0 otherwise,
    G = Σ_{b mod q} w_b e(P(b)/q),
    E_b(y) = Σ_{1≤n≤y, n≡b mod q} Λ(n) − w_b y,
    D = X⁻¹ Σ_{b mod q} sup_{0≤y≤X} |E_b(y)|.

Partial summation within each residue class gives the exact equality

    X⁻¹ Σ_{1≤n≤X} Λ(n)e(Q(n))
      = (G/X) ∫₀^X e(β(t)) dt
        + X⁻¹ Σ_{b mod q} e(P(b)/q)
          [e(β(X)) E_b(X) − ∫₀^X E_b(t) 2πi β′(t)e(β(t)) dt].

Indeed the class phase from P is constant, E_b(0) = 0, and the smooth
part of the cumulative class mass has derivative w_b. The absolute value
of the left side is therefore at most

    |G| + (1 + 2π ∫₀^X |β′(t)| dt) D.

This preserves the signed complete sum G before using the triangle
inequality. For varying q, a fixed-modulus prime number theorem alone
does not control D at a prescribed X. Decay of this error, cancellation
of G, and treatment of phases away from rational approximations remain
separate requirements for such a route.
