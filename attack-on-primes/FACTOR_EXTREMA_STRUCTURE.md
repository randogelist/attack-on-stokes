# STRUCTURAL MINFAC / MAXFAC THEORY

Branch: `main`  
Target: B-Tier structural arithmetic package  
Package: `attack-on-primes`  
Provider observation: `randogelist/workflows-paradise@286f544daf68c3dbb0aba5f3493f105d92157d78`

This document is universal in the integer `n`. It does not select a record
prime, Mersenne number, search interval, or numerical example.

## 1. Three extrema, not two

The word `maxfac` is ambiguous. For `n > 1`, keep the following functions
separate:

\[
p_-(n):=\operatorname{minFac}(n),
\]

\[
p_+(n):=\max\{p:p\text{ prime and }p\mid n\},
\]

and

\[
c_+(n):=\max\{d:d\mid n,\ d<n\}.
\]

The first two are the least and greatest **prime factors**. The third is the
greatest **proper divisor**. There is also a fourth natural endpoint,

\[
c_-(n):=\min\left\{\frac np:p\text{ prime and }p\mid n\right\}
          =\frac{n}{p_+(n)}.
\]

The canonical names used by the source package are

```text
p_-(n) = Nat.minFac n
p_+(n) = FactorExtrema.maxPrimeFactor n
c_-(n) = FactorExtrema.leastPrimeCoatom n
c_+(n) = FactorExtrema.maxProperFactor n
```

A bare `maxfac` should not be used, because `p_+` and `c_+` have different
algebraic behavior.

## 2. Divisor lattice as a product of chains

Write the prime factorization as

\[
n=\prod_{p\mid n}p^{a_p}.
\]

Every divisor has a unique exponent vector

\[
d=\prod_{p\mid n}p^{e_p},
\qquad
0\le e_p\le a_p.
\]

Therefore the divisor lattice is

\[
\boxed{
\mathcal D(n)
\cong
\prod_{p\mid n}\{0,1,\ldots,a_p\}.
}
\]

Divisibility is coordinatewise order. GCD and LCM are coordinatewise minimum
and maximum. The rank is

\[
\operatorname{rk}(d)=\sum_{p\mid n}e_p,
\]

and the total rank is

\[
\Omega(n)=\sum_{p\mid n}a_p.
\]

Thus every saturated chain from `1` to `n` has length `Ω(n)`.

Two immediate classifications follow:

\[
\boxed{
\mathcal D(n)\text{ is a chain}
\iff n\text{ is a prime power},
}
\]

and

\[
\boxed{
\mathcal D(n)\text{ is Boolean}
\iff n\text{ is squarefree}.
}
\]

The first criterion is the lattice-theoretic meaning of
`p_-(n)=p_+(n)`.

## 3. Divisor complementation is an order anti-automorphism

Define

\[
J_n(d)=\frac nd.
\]

In exponent coordinates,

\[
(e_p)_p\longmapsto(a_p-e_p)_p.
\]

Hence

\[
J_n(J_n(d))=d,
\]

and

\[
d_1\mid d_2
\iff
J_n(d_2)\mid J_n(d_1).
\]

It exchanges meet and join:

\[
J_n(\gcd(d,e))=\operatorname{lcm}(J_n(d),J_n(e)),
\]

\[
J_n(\operatorname{lcm}(d,e))=\gcd(J_n(d),J_n(e)).
\]

Thus the divisor lattice is canonically self-dual.

On logarithmic coordinates,

\[
x=\log d,
\qquad
L=\log n,
\]

this anti-automorphism is literal reflection:

\[
\boxed{x\longmapsto L-x.}
\]

The log-divisor spectrum is therefore centrally symmetric about
`L/2`.

## 4. Atoms, coatoms, and the four-corner rectangle

The atoms of `D(n)` are exactly the prime divisors `p | n`. The coatoms are
exactly

\[
\frac np,
\qquad p\mid n,\ p\text{ prime}.
\]

Complementation pairs them. Numerically,

\[
\boxed{
c_+(n)=\frac{n}{p_-(n)},
\qquad
c_-(n)=\frac{n}{p_+(n)}.
}
\]

Therefore

\[
\boxed{
p_-(n)c_+(n)=n,
\qquad
p_+(n)c_-(n)=n.
}
\]

The least atom maps to the greatest coatom; the greatest atom maps to the
least coatom. Their order is

\[
p_-(n)\le p_+(n),
\qquad
c_-(n)\le c_+(n).
\]

In logarithmic coordinates the four points form a reflected rectangle:

\[
\log c_-=L-\log p_+,
\qquad
\log c_+=L-\log p_-.
\]

Consequently the atom interval and coatom interval have exactly the same
width:

\[
\boxed{
\log\frac{p_+}{p_-}
=
\log\frac{c_+}{c_-}.
}
\]

The prepared source packages these endpoints as `FactorCorners` and proves
that `c_+` is the greatest proper divisor.

## 5. Greatest proper factor is completely determined by `minFac`

The exact identity is

\[
\boxed{
\operatorname{maxProperFactor}(n)
=\frac{n}{\operatorname{minFac}(n)}.
}
\]

For every proper divisor `d | n`,

\[
d\le\frac{n}{\operatorname{minFac}(n)}.
\]

Hence the largest proper factor contains no independent prime-support
information beyond `n` and `minFac(n)`.

Primality is characterized by

\[
\boxed{
\operatorname{maxProperFactor}(n)=1
\iff n\text{ is prime}
}
\qquad(n>1).
\]

This is structurally different from `p_+(n)`, which is an independent endpoint
of prime support.

## 6. Prime support is a union semilattice

Let

\[
\operatorname{Supp}_{\mathbb P}(n)
=\{p:p\text{ prime},\ p\mid n\}.
\]

For positive `a,b`,

\[
\operatorname{Supp}_{\mathbb P}(ab)
=
\operatorname{Supp}_{\mathbb P}(a)
\cup
\operatorname{Supp}_{\mathbb P}(b).
\]

The endpoint maps therefore satisfy the tropical laws

\[
\boxed{
p_-(ab)=\min\{p_-(a),p_-(b)\},
}
\]

\[
\boxed{
p_+(ab)=\max\{p_+(a),p_+(b)\}.
}
\]

The same union law holds under LCM. Under GCD, prime support becomes
intersection, so the endpoints become the least and greatest points of the
common prime support whenever the GCD is nontrivial.

Positive powers preserve prime support:

\[
\boxed{
p_-(n^k)=p_-(n),
\qquad
p_+(n^k)=p_+(n)
}
\qquad(k\ge1).
\]

Thus both prime endpoints depend only on the radical:

\[
p_\pm(n)=p_\pm(\operatorname{rad}n).
\]

The proper-factor endpoint `c_+(n)=n/p_-(n)` does not have radical invariance,
because it retains the exponent mass of `n`.

## 7. Prime-power collapse and support width

The two prime endpoints coincide precisely when prime support has one point:

\[
\boxed{
p_-(n)=p_+(n)
\iff
n\text{ is a prime power}.
}
\]

Define the logarithmic prime-support width

\[
W(n)=\log\frac{p_+(n)}{p_-(n)}.
\]

Then

\[
W(n)\ge0,
\]

and

\[
\boxed{W(n)=0\iff n\text{ is a prime power}.}
\]

Because the coatom interval has the same width, `W(n)` simultaneously measures
spread at the bottom and at the top of the divisor lattice.

If `Ω(n)` is the number of prime factors counted with multiplicity, then

\[
p_-(n)^{\Omega(n)}\le n\le p_+(n)^{\Omega(n)},
\]

or equivalently

\[
\log p_-(n)
\le
\frac{\log n}{\Omega(n)}
\le
\log p_+(n).
\]

The middle term is the average logarithmic prime factor, counted with
multiplicity.

For composite `n`,

\[
p_-(n)p_+(n)\le n.
\]

Equality holds exactly at rank two, i.e. when `n` is a product of two primes
counted with multiplicity. This includes prime squares.

## 8. Two canonical stripping chains

Define the slow and fast coatom maps

\[
T_-(n)=\frac{n}{p_-(n)}=c_+(n),
\]

\[
T_+(n)=\frac{n}{p_+(n)}=c_-(n).
\]

`T_-` chooses the numerically greatest coatom and removes one occurrence of
the smallest prime factor. Iteration extracts prime factors in nondecreasing
order.

`T_+` chooses the numerically least coatom and removes one occurrence of the
greatest prime factor. Iteration extracts prime factors in nonincreasing
order.

Both are saturated descending chains in the divisor lattice, both terminate
at `1`, and both have exactly `Ω(n)` steps. They are opposite deterministic
boundary paths through the exponent box

\[
\prod_{p\mid n}\{0,\ldots,a_p\}.
\]

Thus `minFac` is not merely a one-step selector. Its repeated coatom map is a
canonical complete factorization path, with `maxPrimeFactor(n)` appearing as
the last extracted prime.

## 9. Divisor Mellin polynomial and exact reflection

The multiplicatively natural analytical object is

\[
Z_n(s)
=
\sum_{d\mid n}d^{-s}
=
\sum_{d\mid n}e^{-s\log d}.
\]

Divisor complementation gives the exact functional equation

\[
\boxed{
Z_n(-s)=n^s Z_n(s).
}
\]

After centering,

\[
\widehat Z_n(s)=n^{s/2}Z_n(s),
\]

one gets an even function:

\[
\boxed{
\widehat Z_n(-s)=\widehat Z_n(s).
}
\]

This is the analytical form of reflection about `(log n)/2`.

The finite Euler product is

\[
Z_n(s)
=
\prod_{p^{a_p}\parallel n}
\left(1+p^{-s}+\cdots+p^{-a_ps}\right).
\]

Consequently `Z_n` simultaneously records the product-of-chains geometry and
is multiplicative for coprime integers.

## 10. Exact soft min/max-proper duality

Remove the trivial divisor at each end:

\[
A_n(s)=Z_n(s)-1,
\]

\[
B_n(s)=Z_n(-s)-n^s.
\]

The reflection identity gives

\[
\boxed{B_n(s)=n^s A_n(s).}
\]

For `s>0`, define the soft logarithmic extrema

\[
m_s(n)=-\frac1s\log A_n(s),
\]

\[
M_s(n)=\frac1s\log B_n(s).
\]

Then the duality is exact at every temperature:

\[
\boxed{m_s(n)+M_s(n)=\log n.}
\]

Their zero-temperature limits are

\[
\lim_{s\to\infty}m_s(n)=\log p_-(n),
\]

\[
\lim_{s\to\infty}M_s(n)=\log c_+(n).
\]

So the min-factor and max-proper-factor limits are not two unrelated
optimizations. They are one reflected partition function.

## 11. Gibbs symmetry of the whole divisor spectrum

Define the divisor Gibbs law

\[
\mu_{n,s}(d)
=
\frac{d^{-s}}{Z_n(s)},
\qquad d\mid n.
\]

Let

\[
E_n(s)=\mathbb E_{\mu_{n,s}}[\log d]
      =-\frac{d}{ds}\log Z_n(s).
\]

Differentiating the reflection equation yields

\[
\boxed{E_n(s)+E_n(-s)=\log n.}
\]

At the unbiased point,

\[
\boxed{E_n(0)=\frac12\log n.}
\]

The variance satisfies

\[
\boxed{\operatorname{Var}_{n,s}(\log d)
=\operatorname{Var}_{n,-s}(\log d).}
\]

The Gibbs entropy

\[
H_n(s)=\log Z_n(s)+sE_n(s)
\]

is also even:

\[
\boxed{H_n(-s)=H_n(s).}
\]

At `s=0`, the uniform log-divisor distribution is centrally symmetric, so all
odd centered moments vanish. These identities describe the entire divisor
spectrum, not only its two endpoints.

## 12. Kernel gauge equivalence

Define

\[
K_n^-(s,t)=A_n(s+t)
\]

and

\[
K_n^+(s,t)=B_n(s+t).
\]

Then

\[
\boxed{
K_n^+(s,t)
=n^s n^t K_n^-(s,t).
}
\]

For a finite parameter family `(s_i)`, write

\[
D=\operatorname{diag}(n^{s_i}).
\]

The evaluation matrices obey

\[
\boxed{K^+=D K^- D.}
\]

Therefore the min and max-proper kernels have the same:

- positive-semidefinite status;
- rank and nullity;
- inertia;
- feature-space dimension.

Their determinants differ only by

\[
\det K^+
=
\left(\prod_i n^{s_i}\right)^2\det K^-.
\]

At the reproducing-kernel level, multiplication by the nonvanishing gauge
`s ↦ n^s` identifies the two RKHSs. The max-proper GP is therefore a gauge
copy of the min-factor GP.

## 13. Why max prime factor is different

For prime support, define

\[
P_n(s)=\sum_{p\mid n}p^{-s}.
\]

Then

\[
\log p_-(n)
=-\lim_{s\to\infty}\frac1s\log P_n(s),
\]

\[
\log p_+(n)
=\lim_{s\to\infty}\frac1s\log P_n(-s).
\]

But there is generally no constant `C` satisfying

\[
P_n(-s)=C^sP_n(s)
\quad\text{for all }s.
\]

Such a reflection can occur only when the log-prime support is centrally
symmetric, equivalently when the prime set is closed under `p ↦ C/p`.

This missing reflection is the precise structural boundary:

```text
minFac ↔ maxProperFactor
    exact divisor-complement duality

minFac ↔ maxPrimeFactor
    opposite endpoints of prime support, generally no complement duality
```

## 14. Smooth–rough endpoint duality

For a threshold `y`,

\[
p_-(n)>y
\]

means that `n` has no prime divisor at most `y`: `n` is `y`-rough.

Conversely,

\[
p_+(n)\le y
\]

means that every prime divisor is at most `y`: `n` is `y`-smooth.

Thus

\[
\boxed{
\text{minFac controls roughness},
\qquad
\text{maxPrimeFactor controls smoothness}.
}
\]

These are opposite sieve filtrations of the same prime-support semilattice.

## 15. Prepared Lean source map

### Divisor-lattice extrema

Source: [`FactorExtrema.lean`](FactorExtrema.lean)

Principal declarations:

- `FactorExtrema.maxProperFactor`
- `FactorExtrema.maxPrimeFactor`
- `FactorExtrema.leastPrimeCoatom`
- `FactorExtrema.MAX_PROPER_FACTOR_CHARACTERIZATION`
- `FactorExtrema.minFac_isLeastPrimeAtom`
- `FactorExtrema.maxPrimeFactor_isGreatestPrimeAtom`
- `FactorExtrema.extremal_prime_coatoms`
- `FactorExtrema.canonicalFactorCorners`

Audit surface: [`FactorExtremaWorkCheck.lean`](FactorExtremaWorkCheck.lean)

### Divisor Mellin reflection

Source: [`FactorExtremaMellin.lean`](FactorExtremaMellin.lean)

Principal declarations:

- `FactorExtrema.Mellin.DIVISOR_MELLIN_REFLECTION`
- `FactorExtrema.Mellin.CENTERED_DIVISOR_MELLIN_EVEN`
- `FactorExtrema.Mellin.PROPER_NONTRIVIAL_MELLIN_DUALITY`
- `FactorExtrema.Mellin.MAX_PROPER_MIN_FACTOR_KERNEL_GAUGE`
- `FactorExtrema.Mellin.MELLIN_EXTREMA_DUALITY`

Audit surface:
[`FactorExtremaMellinWorkCheck.lean`](FactorExtremaMellinWorkCheck.lean)

### Prime-support endpoints

Source: [`FactorExtremaPrimeSupport.lean`](FactorExtremaPrimeSupport.lean)

Principal declarations:

- `FactorExtrema.PrimeSupport.MINFAC_MUL_EQ_MIN`
- `FactorExtrema.PrimeSupport.MAX_PRIME_FACTOR_MUL_EQ_MAX`
- `FactorExtrema.PrimeSupport.endpoints_pow`
- `FactorExtrema.PrimeSupport.MINFAC_EQ_MAX_PRIME_FACTOR_IFF_PRIME_POWER`
- `FactorExtrema.PrimeSupport.primeSupportWidth_eq_zero_iff_primePower`
- `FactorExtrema.PrimeSupport.TROPICAL_PRIME_SUPPORT_LAWS`

Audit surface:
[`FactorExtremaPrimeSupportWorkCheck.lean`](FactorExtremaPrimeSupportWorkCheck.lean)

### Structural capstone

Source: [`FactorExtremaStructural.lean`](FactorExtremaStructural.lean)

```lean
FactorExtrema.STRUCTURAL_FACTOR_EXTREMA
    {n : ℕ} (hn : 1 < n) :
    FactorExtrema.StructuralFactorPackage n
```

Global capstone:

```lean
FactorExtrema.UNIVERSAL_STRUCTURAL_FACTOR_THEORY :
    FactorExtrema.UniversalStructuralFactorTheory
```

Audit surface:
[`FactorExtremaStructuralWorkCheck.lean`](FactorExtremaStructuralWorkCheck.lean)

## 16. Evidence boundary

All files are prepared source on `main`. No Lean, Lake, or kernel command was
run in the assistant workspace. No native WSL-Leaner worker was assigned to
these targets. Compilation, theorem-level axiom output, and a native work pass
remain unobserved.

Prepared code is not a verified proof, final certification, database
admission, or evidence that the structural representation reduces the
computational cost of factorization.
