# Prime roots and their relative density

## Scope and status

This package formalizes the least-Mersenne-factor map on odd primes. The
combined package has a matching native work pass on assigned E: worker 11,
including the unique-root theorem, infinitely many roots, finite counting
reduction, and conditional density endpoints. The density module carries
an explicit quantitative sieve hypothesis; a classical paper proof of
that input is described below, but that input has not yet been proved in
this Lean package.

The new generic results do not depend on `RECORD_SEED_IS_PRIME`. Native work
checks remain distinct from final provider certification, database admission,
and publication of a compiled theorem binary.

## Exact definitions

Let

\[
\mathbb P_{\mathrm{odd}}=\{p\in\mathbb N:p\text{ is prime},\ p\ge3\},
\qquad F(p)=\operatorname{minFac}(2^p-1).
\]

Define the nonroots and roots by

\[
\mathcal N=F(\mathbb P_{\mathrm{odd}}),\qquad
\mathcal R=\mathbb P_{\mathrm{odd}}\setminus\mathcal N.
\]

The word "root" means a starting point of a chain for this specific map.
The nonroots are its selected outputs. They are not all prime divisors of
all prime-exponent Mersenne numbers. Predecessor 2 is excluded, so 3 is a root.

The Lean definitions are `OddPrime`, `IsPrimeRoot`, `IsPrimeNonroot`,
`PrimeRoot`, `primeStep`, and `primeChain`, all in namespace
`PrimeSeedAdmissibility`.

## The prime-root theorem

The map

\[
\Phi:\mathcal R\times\mathbb N_0\longrightarrow\mathbb P_{\mathrm{odd}},
\qquad \Phi(r,n)=F^{[n]}(r)
\]

is a bijection. Thus every odd prime has exactly one root and exactly one
depth. Every root generates an infinite chain, and chains from distinct
roots are disjoint.

The main Lean endpoints in `PrimeRootDecomposition.lean` are:

```lean
theorem fromRootDepth_bijective : Function.Bijective fromRootDepth

noncomputable def primeRootEquiv : (PrimeRoot × ℕ) ≃ OddPrime

theorem prime_root_unique_decomposition
    (q : ℕ) (hq : Nat.Prime q) (hq_three : 3 ≤ q) :
    ∃! z : ℕ × ℕ, IsPrimeRoot z.1 ∧ primeChain z.1 z.2 = q
```

### Why the decomposition holds

The verified seed module gives, for each odd prime p,

\[
F(p)\text{ prime},\quad
\operatorname{ord}_{F(p)}(2)=p,\quad
2p\mid F(p)-1,\quad F(p)\ge2p+1.
\]

If two prime inputs have the same successor, comparing the multiplicative
order of 2 at that successor makes the inputs equal. This proves injectivity.

To find a root, repeatedly take a predecessor whenever one exists. Each
predecessor is a strictly smaller natural number, so strong induction gives
termination at a root. For uniqueness, cancel common successors using
injectivity. If the two proposed depths differed, one purported root would
itself have an odd-prime predecessor, contradicting its definition.

The growth bound already proved in `PrimeSeedAdmissibility.lean` is

\[
F^{[n]}(r)+1\ge2^n(r+1).
\]

Growth along each individual chain does not assert that F preserves the
order of different inputs. Also, the decomposition alone does not imply
that the set of roots is infinite; that has a separate elementary argument.

### Infinitely many roots and the predecessor test

`PrimeRootInfinitude.lean` gives the exact test, for an odd prime q and
m = ord_q(2):

\[
q\in\mathcal N\quad\Longleftrightarrow\quad
m\text{ is an odd prime and }F(m)=q.
\]

The least-factor equality is essential. Prime multiplicative order by
itself does not make q a selected successor.

The module also proves that every prime q congruent to 3 or 5 modulo 8 is
a root. If q had an odd-prime predecessor p, then 2 would have odd order p
modulo q and would therefore be a square modulo q. The supplement to
quadratic reciprocity rules that out in those two residue classes.

For infinitude, start with any finite set of roots and let P be its product.
All factors are odd, including the empty-product case P = 1. Thus
N = 4P−1 is congruent to 3 modulo 8, and its Jacobi symbol (2/N) is −1.
Some prime divisor q of N has (2/q) = −1. Two is a nonsquare modulo q, so
q is a root. It cannot be one of the original roots: otherwise q would
divide both P and 4P−1, hence would divide 1.

The endpoints `primeRoots_infinite` and `exists_primeRoot_gt` express,
respectively, an infinite root set and the existence of a root beyond every
natural-number bound. This proof uses neither a sieve estimate nor a
prime-number theorem.

## Native verification

- Checked source: `acd8b72d54c21756f0bad28aff9e46cda2dfb06f`.
- Combined target: `+PrimeRootWorkCheck:leanArts`.
- Worker: `leaner-e-11`, observed runner `Leaner-11`.
- Request: `prime-root-combined-acd8b72-e11-20261206205754z`.
- Native completion: 6 December 2026, 21:01:45 UTC
  (22:01:45 Europe/Berlin); exit 0, phase `build`.
- The run actually compiled the infinitude, density, and sieve-reduction
  modules and all their work checks; the prior decomposition was reused.
- All 23 reported axiom checks, including the eight aggregate endpoint
  checks, contain only `propext`, `Classical.choice`, and `Quot.sound`.
  No project axiom and no `sorryAx` appear.
- Two non-fatal tactic-style suggestions appeared in the infinitude source.

| Component | Native result | Mathematical input still explicit |
| --- | --- | --- |
| Unique root and depth, bijection, disjoint infinite chains | Pass | None |
| Exact predecessor test and infinitely many roots | Pass | None |
| Finite reduction to prime-pair counts | Pass | Natural cutoff inequality |
| Counting partition and Chebyshev denominator bound | Pass | None |
| Density one and quantitative density error | Pass | `NonrootSieveCountingBound` |
| Proof of `NonrootSieveCountingBound` | Open | Uniform analytic sieve and its estimates |

[Exact combined native job](https://github.com/randogelist/test/actions/runs/47700872259/job/146244457110)
and [complete structured receipt](PRIME_ROOT_NATIVE_RESULT.json).
The receipt retains the earlier successful decomposition check and the
initial density membership-proof failure, which the checked source repairs.
The [earlier decomposition receipt](PRIME_ROOT_DECOMPOSITION_NATIVE_RESULT.json)
also remains available separately.

This is native work-check evidence for the exact source and explicit theorem
signatures. Final provider certification, database admission, and published
binary delivery remain separate stages.

## Density: exact statement and formal boundary

For integer X, define

\[
R(X)=\#\{r\in\mathcal R:r\le X\},\quad
N(X)=\#\{q\in\mathcal N:q\le X\},\quad
\pi_{\mathrm{odd}}(X)=\#\{p\in\mathbb P_{\mathrm{odd}}:p\le X\}.
\]

The intended relative-density theorem is

\[
\frac{R(X)}{\pi_{\mathrm{odd}}(X)}\longrightarrow1.
\]

Its denominator counts odd primes, not all natural numbers.

`PrimeRootDensity.lean` proves the exact partition

\[
R(X)+N(X)=\pi_{\mathrm{odd}}(X),
\]

an eventual lower bound derived from mathlib's `Chebyshev.pi_ge`,

\[
\pi_{\mathrm{odd}}(X)\ge\frac{\log2}{2}\frac{X}{\log X},
\]

and the limit \(\log\log X/\log X\to0\). It then proves

```lean
theorem PRIME_ROOT_DENSITY_ONE_OF_SIEVE_BOUND
    (hbound : NonrootSieveCountingBound) :
    Tendsto (fun X : ℕ => (rootCount X : ℝ) / oddPrimeCount X)
      atTop (𝓝 1)
```

The explicit input means

\[
\exists C>0,\quad\forall\text{ sufficiently large }X\in\mathbb N,
\qquad N(X)\le C\frac{X\log\log X}{(\log X)^2}.
\]

The quantitative endpoint `PRIME_ROOT_DENSITY_ERROR_OF_SIEVE_BOUND` also
gives an eventual positive-constant bound

\[
0\le1-\frac{R(X)}{\pi_{\mathrm{odd}}(X)}
\le D\frac{\log\log X}{\log X}.
\]

`NonrootSieveCountingBound` is a proposition definition. This package does
not declare it as an axiom or provide a proof of it. Consequently the
Lean density endpoint remains conditional even though the required input
follows from established classical sieve theory.

## The remaining analytic input: a paper proof

Luca and Pomerance's *On the range of Carmichael's universal-exponent
function*, Lemma 3.1, supplies an absolute uniform bound

\[
\#\{p\le t:p\text{ prime and }ap+1\text{ prime}\}
\ll\frac{a}{\varphi(a)}\frac{t}{(\log t)^2}
\quad(a\ge1,\ t>1).
\]

Primary source: [author PDF, Lemma 3.1, PDF page 7](https://math.dartmouth.edu/~carlp/rangeoflambda13.pdf).
Published in *Acta Arithmetica* 162 (2014), 289–308,
[DOI 10.4064/aa162-3-6](https://doi.org/10.4064/aa162-3-6).

Here is the derivation for the selected-successor map. Write L = log X and
split predecessor primes at Y = X/L, for sufficiently large X.

1. Predecessors p ≤ Y produce at most π(Y) selected outputs. Chebyshev's
   upper bound and log Y ≥ L/2 give O(X/L²). This uses the fact that F
   chooses one output for each input; injectivity is not needed here.
2. A predecessor p > Y with F(p) ≤ X satisfies F(p) = 2kp+1 with
   1 ≤ k < L/2. For each k, the cited sieve with a = 2k and t = X/(2k)
   bounds its contribution by O(X/(φ(2k)L²)), because
   log(X/(2k)) ≥ L−log L ≥ L/2 uniformly in this range.
3. Sum over k. The elementary bound
   Σ_{n≤K} 1/φ(n) ≤ e(1+log K), together with φ(2k) ≥ φ(k), makes
   the large-predecessor contribution O(X log log X/L²).

For completeness, the reciprocal-totient bound follows by expanding

\[
\frac n{\varphi(n)}=\sum_{d\mid n}\frac{\mu(d)^2}{\varphi(d)}.
\]

After summing and bounding the harmonic sum by 1+log K, the residual sum
is at most

\[
\prod_{\substack{\ell\le K\\\ell\ \mathrm{prime}}}
\left(1+\frac1{\ell(\ell-1)}\right)
\le\exp\left(\sum_{n=2}^{K}\frac1{n(n-1)}\right)\le e.
\]

Combining the two predecessor ranges proves the required numerator
estimate on paper. Together with the already formalized denominator
bound, it gives the density-one statement. This argument uses no
unproved hypothesis about prime distribution.

### Finite reduction in Lean

`PrimeRootSieveReduction.lean` isolates the exact combinatorial bridge.
For natural X,Y,K with X ≤ 2(Y+1)(K+1), it proves

\[
N(X)\le\pi_{\mathrm{odd}}(Y)+\sum_{k=0}^{K} A_k(X),
\]

where A_k(X) counts odd primes p ≤ X for which 2kp+1 is prime and ≤ X.
The k = 0 summand is empty. The proof covers nonroots by small selected
successors and these linear-form prime pairs, then takes finite cardinalities.
It does not assume the analytic estimate being sought.

### Work still needed for an unconditional Lean density endpoint

The pinned mathlib revision is
`db584cd6d46c92f209a44c0f1c829460d327499d`.
Its [Selberg sieve source](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/NumberTheory/SelbergSieve.lean)
provides abstract upper-bound weights and main-term diagonalization. It
does not provide the uniform two-prime numerical estimate above.

An unconditional formal density theorem therefore still needs the pair-sieve
proof, its uniform parameter estimates, the reciprocal-totient bound, and
the asymptotic specialization of the finite reduction. A literature citation
does not fill that Lean proof obligation. No new axiom has been inserted to
hide it.

The machine-readable open obligations are recorded in
[PRIME_ROOT_DENSITY_OBLIGATIONS.json](PRIME_ROOT_DENSITY_OBLIGATIONS.json).

The associated reciprocal-summability claim also follows on paper by partial
summation from the numerator estimate. It is not asserted as a completed Lean
endpoint by this module.
