# FACTOR EXTREMA — THERMODYNAMICS AND REFLECTION RIGIDITY

Branch: `main`  
Target: B-Tier structural analysis  
Package: `attack-on-primes`

This continuation studies the whole divisor and prime-support spectra. It is
universal in `n` and uses no selected numerical example.

## 1. Complement orbits and the square fixed point

For `n>0`, divisor complementation

\[
J_n(d)=\frac nd
\]

is an involution. Every orbit has two points except when

\[
d=J_n(d),
\]

which is equivalent to

\[
d^2=n.
\]

Therefore there is a fixed divisor exactly when `n` is a square, and then the
fixed point is unique:

\[
\boxed{d=\sqrt n.}
\]

Consequences:

\[
\boxed{\tau(n)\text{ is odd}\iff n\text{ is a square},}
\]

and

\[
\boxed{
\prod_{d\mid n}d=n^{\tau(n)/2}.
}
\]

The exponent `τ(n)/2` is interpreted in the paired-orbit sense; when `n` is a
square, the unpaired factor `√n` supplies the half power.

Taking logarithms gives

\[
\boxed{
\sum_{d\mid n}\log d
=\frac{\tau(n)}2\log n.
}
\]

Thus the mean logarithm of a uniformly chosen divisor is always

\[
\boxed{\frac12\log n.}
\]

## 2. Rank palindromy

Write

\[
n=\prod_{i=1}^r p_i^{a_i}
\]

and

\[
d=\prod_{i=1}^r p_i^{e_i}.
\]

Use the divisor-lattice rank

\[
\operatorname{rk}(d)=\Omega(d)=\sum_i e_i.
\]

Complementation gives

\[
\operatorname{rk}(J_n(d))
=\Omega(n)-\operatorname{rk}(d).
\]

Hence the rank-generating polynomial

\[
R_n(z)
=\sum_{d\mid n}z^{\Omega(d)}
=\prod_{i=1}^r(1+z+\cdots+z^{a_i})
\]

is palindromic:

\[
\boxed{
z^{\Omega(n)}R_n(z^{-1})=R_n(z).}
\]

If `r_k(n)` denotes the number of divisors of rank `k`, then

\[
\boxed{
r_k(n)=r_{\Omega(n)-k}(n).}
\]

Atoms occupy rank one. Coatoms occupy rank `Ω(n)-1`. The complement map gives
a canonical bijection between them, explaining why their common cardinality
is the number `ω(n)` of distinct prime factors.

## 3. Uniform divisor law as independent coordinates

Choose a divisor uniformly from `D(n)`. In exponent coordinates this is
exactly the product law

\[
E_i\sim\operatorname{Unif}\{0,1,\ldots,a_i\},
\qquad
\log D=\sum_iE_i\log p_i,
\]

with independent `E_i`.

Therefore

\[
\mathbb E[E_i]=\frac{a_i}{2},
\]

and

\[
\operatorname{Var}(E_i)=\frac{a_i(a_i+2)}{12}.
\]

It follows that

\[
\boxed{
\mathbb E[\log D]=\frac12\log n,
}
\]

and the exact log-divisor variance is

\[
\boxed{
\operatorname{Var}(\log D)
=
\sum_{p^a\parallel n}
\frac{a(a+2)}{12}(\log p)^2.
}
\]

Because `\log D-(1/2)\log n` has a symmetric distribution, every odd centered
moment vanishes:

\[
\boxed{
\mathbb E\left[
\left(\log D-\frac12\log n\right)^{2j+1}
\right]=0.
}
\]

This symmetry concerns the complete divisor spectrum, not only its extrema.

## 4. Divisor Gibbs law factorizes prime by prime

Define

\[
Z_n(s)=\sum_{d\mid n}d^{-s}
\]

and

\[
\mu_{n,s}(d)=\frac{d^{-s}}{Z_n(s)}.
\]

The Euler product is finite and exact:

\[
\boxed{
Z_n(s)=
\prod_{p^a\parallel n}
\left(1+p^{-s}+\cdots+p^{-as}\right).
}
\]

Thus under `μ_{n,s}`, the prime exponents remain independent. For

\[
r_p=p^{-s},
\]

the exponent law is the truncated geometric distribution

\[
\mathbb P_s(E_p=e)
=
\frac{r_p^e}{1+r_p+\cdots+r_p^a},
\qquad 0\le e\le a.
\]

For `s\ne0`, its mean is

\[
\boxed{
\mathbb E_s[E_p]
=
\frac{r_p}{1-r_p}
-
\frac{(a+1)r_p^{a+1}}{1-r_p^{a+1}}.
}
\]

Therefore the full Gibbs expectation decomposes as

\[
\boxed{
\mathbb E_s[\log D]
=
\sum_{p^a\parallel n}
\mathbb E_s[E_p]\log p.
}
\]

No interaction term appears: the thermodynamics of the divisor lattice is a
finite product of one-dimensional truncated-geometric systems.

## 5. Complement transports positive temperature to negative temperature

The Mellin reflection

\[
Z_n(-s)=n^sZ_n(s)
\]

has a measure-level form. For every divisor `d`,

\[
\boxed{
\mu_{n,s}(J_n(d))=\mu_{n,-s}(d).
}
\]

Equivalently,

\[
\boxed{(J_n)_*\mu_{n,s}=\mu_{n,-s}.}
\]

If

\[
X_s=\log D,
\qquad D\sim\mu_{n,s},
\]

then

\[
\boxed{
X_{-s}\ \overset{d}=\ \log n-X_s.
}
\]

This distributional identity implies all moment symmetries at once.

Let

\[
E_n(s)=\mathbb E_s[X_s].
\]

Then

\[
\boxed{E_n(s)+E_n(-s)=\log n.}
\]

For centered moments,

\[
\boxed{
\mathbb E_{-s}
[(X_{-s}-E_n(-s))^k]
=
(-1)^k
\mathbb E_s[(X_s-E_n(s))^k].
}
\]

In particular:

\[
\operatorname{Var}_{-s}(X)=\operatorname{Var}_s(X),
\]

while centered odd moments change sign.

## 6. Convexity and monotone motion between the two ends

Let

\[
\Psi_n(s)=\log Z_n(s).
\]

Then

\[
\Psi_n'(s)=-E_n(s),
\]

and

\[
\boxed{
\Psi_n''(s)=\operatorname{Var}_s(\log D)\ge0.
}
\]

So `Ψ_n` is convex and the Gibbs expectation is nonincreasing:

\[
E_n'(s)=-\operatorname{Var}_s(\log D)\le0.
\]

For `n>1`, the variance is positive at every finite `s`, hence the motion is
strict:

\[
\boxed{
E_n(s)\text{ decreases continuously from }\log n\text{ to }0.
}
\]

More precisely,

\[
\lim_{s\to-\infty}E_n(s)=\log n,
\qquad
E_n(0)=\frac12\log n,
\qquad
\lim_{s\to+\infty}E_n(s)=0.
\]

The centered free energy

\[
\widehat\Psi_n(s)
=
\Psi_n(s)-\frac{s}{2}\log n
\]

is even and convex.

## 7. Entropy reflection

The Gibbs entropy is

\[
H_n(s)
=-\sum_{d\mid n}\mu_{n,s}(d)\log\mu_{n,s}(d)
=
\log Z_n(s)+sE_n(s).
\]

Using the measure reflection,

\[
\boxed{H_n(-s)=H_n(s).}
\]

Entropy is maximal at `s=0`, where the divisor law is uniform:

\[
H_n(0)=\log\tau(n).
\]

It tends to zero at both ends because the Gibbs law concentrates at a single
extreme divisor:

\[
\lim_{|s|\to\infty}H_n(s)=0.
\]

Thus the positive- and negative-temperature phases have exactly the same
information loss, reflected through divisor complementation.

## 8. Coatom tropical laws under multiplication

Let

\[
p_-(n)=\operatorname{minFac}(n),
\qquad
p_+(n)=\operatorname{maxPrimeFactor}(n),
\]

\[
c_+(n)=\frac{n}{p_-(n)},
\qquad
c_-(n)=\frac{n}{p_+(n)}.
\]

Because prime support of a product is a union,

\[
p_-(ab)=\min(p_-(a),p_-(b)),
\]

\[
p_+(ab)=\max(p_+(a),p_+(b)).
\]

Complementing these identities gives the coatom laws

\[
\boxed{
c_+(ab)
=
\max\bigl(bc_+(a),\ ac_+(b)\bigr),}
\]

\[
\boxed{
c_-(ab)
=
\min\bigl(bc_-(a),\ ac_-(b)\bigr).}
\]

After normalizing by the integer, define

\[
\rho_+(n)=\frac{c_+(n)}n=\frac1{p_-(n)},
\]

\[
\rho_-(n)=\frac{c_-(n)}n=\frac1{p_+(n)}.
\]

Then multiplication becomes pure max/min:

\[
\boxed{
\rho_+(ab)=\max(\rho_+(a),\rho_+(b)),
}
\]

\[
\boxed{
\rho_-(ab)=\min(\rho_-(a),\rho_-(b)).
}
\]

The four corners therefore form two dual tropical endpoint pairs.

## 9. Atom–coatom width and rank-two equality

The common logarithmic width is

\[
W(n)
=
\log\frac{p_+(n)}{p_-(n)}
=
\log\frac{c_+(n)}{c_-(n)}.
\]

It vanishes exactly for prime powers.

For composite `n`,

\[
\boxed{p_-(n)p_+(n)\le n.}
\]

The complementary statement is

\[
\boxed{c_-(n)c_+(n)\ge n.}
\]

Both inequalities are equalities exactly when

\[
\Omega(n)=2,
\]

i.e. when `n` is a product of two primes counted with multiplicity. This is
the exact rank-two boundary between the atom and coatom rectangles.

## 10. Exact soft-extremum duality and error bounds

Remove the trivial endpoints from the full divisor partition function:

\[
A_n(s)=\sum_{\substack{d\mid n\\d>1}}d^{-s},
\]

\[
B_n(s)=\sum_{\substack{d\mid n\\d<n}}d^s.
\]

Then

\[
B_n(s)=n^sA_n(s).
\]

Define

\[
m_s(n)=-\frac1s\log A_n(s),
\qquad
M_s(n)=\frac1s\log B_n(s).
\]

For every `s>0`,

\[
\boxed{m_s(n)+M_s(n)=\log n.}
\]

Let

\[
k=\tau(n)-1.
\]

The standard finite log-sum-exp bounds give

\[
\boxed{
\log p_-(n)-\frac{\log k}{s}
\le m_s(n)\le\log p_-(n),}
\]

and

\[
\boxed{
\log c_+(n)
\le M_s(n)
\le\log c_+(n)+\frac{\log k}{s}.}
\]

The two errors are exactly complementary because their sum is identically
zero after subtracting `log n`.

## 11. Gap-sensitive recovery and the next spectral point

Let the nontrivial divisors be ordered

\[
p_-(n)=d_1<d_2<\cdots<d_k=n.
\]

Then

\[
A_n(s)
=d_1^{-s}
\left(
1+\sum_{j=2}^k e^{-s(\log d_j-\log d_1)}
\right).
\]

The convergence rate of the soft minimum is controlled by the first divisor
gap

\[
\Delta_1(n)=\log\frac{d_2}{d_1}.
\]

Specifically,

\[
0\le
\log p_-(n)-m_s(n)
\le
\frac1s\log\left(1+(k-1)e^{-s\Delta_1(n)}\right).
\]

By complement reflection, the same gap controls the top proper-divisor edge:

\[
\frac{c_+(n)}{c_2^+(n)}
=
\frac{d_2}{d_1},
\]

where `c_2^+` is the second-largest proper divisor.

After subtracting the leading exponential term, the same procedure recovers
`d_2`, then `d_3`, and so on. Thus the Mellin polynomial contains the entire
ordered divisor spectrum through successive tropical deflation. This is an
exact identifiability statement, not an efficiency claim.

## 12. Prime-support Mellin reflection is rigid

Define the distinct-prime partition function

\[
P_n(s)=\sum_{p\mid n}p^{-s}.
\]

It always recovers the prime endpoints by tropical limits:

\[
\log p_-(n)
=-\lim_{s\to\infty}\frac1s\log P_n(s),
\]

\[
\log p_+(n)
=\lim_{s\to\infty}\frac1s\log P_n(-s).
\]

Unlike the full divisor polynomial, a reflection

\[
P_n(-s)=C^sP_n(s)
\quad\text{for all real }s
\]

is highly rigid. It means that the distinct-prime support is closed under

\[
p\longmapsto\frac Cp.
\]

Unique factorization implies that a set of distinct primes with this symmetry
has at most two elements. Therefore, for `n>1`,

\[
\boxed{
\exists C>0\ \forall s,\ P_n(-s)=C^sP_n(s)
\iff
\omega(n)\le2.}
\]

The gauge is forced:

- if prime support is `{p}`, then `C=p^2`;
- if prime support is `{p,q}` with `p\ne q`, then `C=pq`.

Hence exact prime-endpoint reflection characterizes integers supported on at
most two distinct primes. Full divisor reflection, by contrast, holds for
every positive integer.

## 13. Information hierarchy

The four extremal quantities carry different information:

```text
n and p_-(n)
    determine c_+(n) exactly

n and p_+(n)
    determine c_-(n) exactly

p_-(n) and p_+(n)
    determine only the endpoints of prime support

all iterations of p_-
    recover the complete prime factor multiset in ascending order

all iterations of p_+
    recover the same multiset in descending order

Z_n(s) as an exact exponential polynomial
    determines the complete divisor spectrum
```

Thus `maxProperFactor` is exactly equivalent data to `minFac` once `n` is
known. `maxPrimeFactor` is a genuinely separate endpoint, but repeated
stripping by either prime endpoint recovers the same full factorization.

## 14. Formalization boundary

The repository currently prepares Lean source for:

- divisor-complement involution and order reversal;
- least/greatest prime atoms and complementary coatoms;
- greatest-proper-divisor characterization;
- prime-support tropical product laws;
- prime-power endpoint collapse;
- divisor Mellin reflection and min/max-proper kernel gauge.

The following statements in this document remain B-Tier strengthening targets:

- the full product-of-chains lattice equivalence;
- rank-polynomial palindromy;
- the explicit uniform log-divisor variance formula;
- Gibbs measure pushforward under complementation;
- entropy and all-moment parity;
- coatom product laws;
- rank-two equality characterization;
- gap-sensitive tropical deflation;
- prime-support reflection rigidity.

No Lean, Lake, or kernel command has been run in the assistant workspace. No
native WSL-Leaner worker has been assigned to these targets. Prepared source
and B-Tier derivations are not native verification, final certification, or a
factorization-complexity improvement.
