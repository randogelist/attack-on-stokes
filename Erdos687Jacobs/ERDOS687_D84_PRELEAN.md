# Erdős 687 — D84 pre-Lean specification

Branch: main  
Target: D12 / large-prime multi-occupancy  
Mode: pre-Lean static preparation  
Pinned toolchain: Lean 4.33.0  
Pinned mathlib: db584cd6d46c92f209a44c0f1c829460d327499d

## 1. Exact finite model

Let S : Finset ℕ be contained in Icc 1 y. Let P : Finset ℕ consist of primes strictly larger than u. Let a : ℕ → ℕ be an arbitrary residue assignment. Define

\[
H_p=\{n\in S:n\bmod p=a(p)\bmod p\}.
\]

Assume \(u^2>y\).

For distinct p,q in P, two distinct elements n,m in H_p ∩ H_q would satisfy

\[
p\mid n-m,\qquad q\mid n-m,\qquad pq\mid n-m.
\]

But \(0<|n-m|<y<u^2<pq\), a contradiction. Therefore

\[
|H_p\cap H_q|\le1.
\]

This is the finite CRT uniqueness lemma used by the LeftToSolve R2 reduction, now with the stronger cutoff u>√y.

## 2. D84 target declaration

\[
\boxed{\sum_{p\in P}\binom{|H_p|}{2}\le\binom{|S|}{2}.}
\]

Lean design:

- Define residueClassHit S a p.
- Define hitPairs p := (residueClassHit S a p).powersetCard 2.
- Prove hitPairs p and hitPairs q are disjoint for distinct primes, using the CRT uniqueness lemma.
- Embed the union of all hitPairs p into S.powersetCard 2.
- Use the pinned Mathlib theorem Finset.card_powersetCard to identify each cardinality with Nat.choose.
- Prove the finite disjoint-union cardinal inequality.

The pinned source confirms Finset.card_powersetCard in Mathlib/Data/Finset/Powerset.lean. The product/filter alternative is available through Finset.card_product in Mathlib/Data/Finset/Prod.lean, but powersetCard 2 gives the cleanest unordered-pair representation.

## 3. Correct consequence and scale

Write m=|S|, K_+=|{p in P:|H_p|>0}|, and t_p=|H_p|. D84 implies

\[
\sum_{t_p>0}(t_p-1)^2\le m(m-1)
\]

and hence

\[
\sum_{p\in P}t_p\le K_++\sqrt{K_+m(m-1)}.
\]

After division by m, the second term is approximately √K_+, not √(K_+/m). Thus m≫K_+ closes the singleton budget but does not close the union of multi-hit classes.

This correction is mandatory in every subsequent derivation.

## 4. Exact OpenAI Theorem 1.2 cutoff match

The upstream R2.H1.R1 reduction states the arbitrary-residue survivor input with

\[
Y_0=\left\lfloor\frac{u^2}{(\log u)^2}\right\rfloor,\quad
w=\frac{\log u}{(\log\log u)^2},\quad
B=\frac{\log u}{\log w},\quad
V_0=\prod_{p\le w}(1-1/p),
\]

and survivor lower bound \(cY_0V_0/B^2\) in [1,Y_0], after one arbitrary forbidden class for every prime p≤u.

Set \(u=\sqrt y\log\sqrt y\). Then \(u^2>y\) and \(Y_0\asymp y\). Mertens' lower bound yields the conservative estimate

\[
|S|\gg\frac{y}{(\log y)^2},
\]

uniformly in the residue assignment, conditional on that external theorem. At \(y=x(\log x)^{2+\varepsilon}(\log\log x)^C\), this is

\[
|S|\gg x(\log x)^\varepsilon(\log\log x)^C.
\]

All primes p≤u are included in the initial sieve; every remaining prime has pq>u²>y, so D84 applies to the remaining family.

## 5. Remaining analytic obstruction

D84 only controls pair incidences. The target still requires

\[
\left|\bigcup_{u<p\le x}H_p\right|<|S|,
\]

or a direct construction of a survivor outside the union.

The sets H_p are not arbitrary hyperedges: they are intersections of the sifted set with arithmetic progressions modulo distinct large primes. A successful improvement must use this arithmetic structure beyond pairwise intersection uniqueness, for example through a distribution estimate for large prime factors of differences of survivors or a direct lower-bound sieve for the complement.

No such estimate has been proved in this pre-Lean round.

## 6. Native dependency and execution boundary

Proposed future modules:

1. D84ResidueClass.lean: hit sets, two-point CRT uniqueness, pair-set disjointness, D84.
2. D84Scale.lean: Cauchy consequence and singleton-budget comparison only.
3. No change to ConditionalClosure.lean until the multi-occupancy arithmetic input is closed.

No sorry, axiom, or placeholder theorem should be introduced to represent D82. This is static preparation only: no local Lean/Lake/kernel execution, no CI submission, and no evidence promotion.
