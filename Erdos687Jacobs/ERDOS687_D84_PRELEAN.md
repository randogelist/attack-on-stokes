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


## 7. Pinned finite-union API verified

At pinned mathlib db584cd6d46c92f209a44c0f1c829460d327499d, the source Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean contains:

- Finset.card_biUnion: cardinality of a pairwise-disjoint finite union equals the sum of the cardinalities.
- Finset.card_biUnion_le: general union upper bound.
- Finset.card_disjiUnion: cardinality formula for an explicitly disjoint union.

Mathlib/Data/Finset/Powerset.lean contains Finset.card_powersetCard.

This fixes the intended D84 Lean implementation path:
1. hitPairs p := (residueClassHit S a p).powersetCard 2.
2. Prove Set.PairwiseDisjoint for fun p => hitPairs p on the finite prime set P.
3. Form P.biUnion hitPairs.
4. Prove this union is a subset of S.powersetCard 2.
5. Rewrite card_biUnion and card_powersetCard.

No Sym2 API is needed. This is a smaller and more robust proof than the earlier product/filter plan.

## 8. D87 — global difference-variance identity

For S subset [1,y], let m=|S|, and define

\[
r_S(d)=|\{(n,n')\in S^2:n<n',\ n'-n=d\}|.
\]

For each prime p and residue a, let C_p(a)=|S intersect (a mod p)|, and put

\[
V_p=\sum_{a\bmod p}(C_p(a)-m/p)^2.
\]

Exact counting of ordered pairs by their difference gives

\[
V_p=m+2\sum_{1\le d<y,\ p\mid d}r_S(d)-m^2/p.
\]

Summing over the remaining primes P=(u,x] gives

\[
\sum_{p\in P}V_p
=|P|m+
2\sum_{d<y}r_S(d)\,\omega_P(d)
-m^2\sum_{p\in P}1/p,
\]

where omega_P(d)=|{p in P:p divides d}|.

Since u^2>y, every positive d<y has at most one prime divisor in P, so omega_P(d)<=1. Also sum_{d<y}r_S(d)=choose(m,2). Hence

\[
0\le\sum_{p\in P}V_p
\le |P|m+m(m-1)-m^2\sum_{p\in P}1/p.
\]

For the matched cutoff u=sqrt(y)log(sqrt(y)), Mertens gives sum_{u<p<=x}1/p -> log 2 in the target range. Thus

\[
\sum_{p\in P}V_p
\le (1-\log2+o(1))m^2+|P|m.
\]

This is an exact global L2 variance budget. It is not yet a bound for the adversarial maximum occupancies. Cauchy only yields

\[
\sum_{p\in P}\max_a(C_p(a)-m/p)_+
\le \sqrt{|P|\sum_p V_p}
\ll m\sqrt{|P|},
\]

which is too large. D87 therefore identifies a real aggregate energy structure but does not close D82.

Classification: D87 AX identity and bound; the upgrade from global L2 variance to a sublinear total of adversarial maxima remains WX.

## 9. Next analytic target

The useful strengthening is not another unweighted pair count. It must exploit the specific difference multiplicities r_S(d) and the fact that the chosen residue a_p selects one fiber of the map n -> n mod p.

Candidate target:
- A weighted maximal-fiber inequality for the family of maps S -> Z/pZ, with the divisor support of differences d=n'-n retained.
- Or a direct uncovered-set lower-bound sieve, using the exact CRT intersections and a positive majorant.

A proof that merely bounds sum_p V_p and applies Cauchy over p cannot reach D82.

Static pre-Lean only. No Lean source or package imports changed; no local execution or CI submission.


## 10. D88 — transpose the large-prime fiber into the residue parameter

Fix a remaining prime p>u and choose representatives a in {0,...,p-1}. Write

\[
T_p(a)=|\{k\in\mathbb Z:1\le a+kp\le y,\ a+kp\in S\}|.
\]

Then \(T_p(a)=|H_p(a)|\), and the number of possible k-values is at most \(L_p=\lceil y/p\rceil+1\).

For every q≤u, the condition \(a+kp\not\equiv a_q\pmod q\) is equivalent, since p is invertible modulo q, to

\[
a\not\equiv a_q-kp\pmod q.
\]

For a fixed r-element set K of distinct k-values, the simultaneous conditions \(a+kp\in S\) for all k∈K therefore require a to avoid the residue set

\[
\{a_q-kp\bmod q:k\in K\}
\]

for every q≤u. If q>L_p, the residues in this set are pairwise distinct, because distinct k,k' satisfy \(0<|k-k'|<q\).

Consequently, for each K the admissible a-values form a one-dimensional sifted set in [0,p), with exactly r forbidden residues modulo every prime q in (L_p,u]. This is a transpose of the original problem: the variable is now the residue label a_p, and the sieve dimension is r.

The exact r-th moment identity is

\[
\sum_{a\bmod p}\binom{T_p(a)}r
=
\sum_{\substack{K\subseteq\mathcal K_p\\|K|=r}}
\#\{a\bmod p:\ a+kp\in S\ \forall k\in K\},
\]

where \(\mathcal K_p\) is the full set of k with \(1\le a+kp\le y\) interpreted for the chosen representative a; for a fully canonical statement use the pairs \((a,k)\) with \(a\in[0,p)\) and \(1\le a+kp\le y\), then sum over K after fixing the common admissible k-window. The moment identity must be formalized with this endpoint dependence handled explicitly; do not silently treat \(\mathcal K_p\) as independent of a.

A safer fixed-window version is to choose an interval J_p of k-values such that \(1\le a+kp\le y\) for every a∈[0,p) and k∈J_p. Then define \(T_{p,J}(a)\) by restricting k to J_p. The exact moment identity holds for this fixed J_p. Boundary k-values are handled by at most two partial windows, or by partitioning [1,y] into complete p-blocks plus one remainder. This is the preferred formalization.

Classification: AX for the residue transformation and fixed-window moment identity.

## 11. D89 — high-moment sieve target and level barrier

For fixed p and a fixed r-element set K of k-values in a complete p-block, the admissible a-values avoid r distinct residues modulo each prime q>L_p. A hypothetical uniform upper-sieve estimate of the form

\[
A_{p,K}\le p\,\Delta_r(L_p,u)+\mathcal R_{p,K}
\]

would imply, after summing K,

\[
\binom{T_{p,J}(a)}r
\le \binom{|J_p|}r
\left(p\,\Delta_r+\mathcal R\right).
\]

This is the correct high-moment receiver for bounding the maximum fiber over all adversarial a_p.

The expected local density from q∈(L_p,u] is

\[
\Delta_r\approx\prod_{L_p<q\le u}(1-r/q)
\asymp
\left(\frac{\log L_p}{\log u}\right)^r
\]

when r is fixed and the product range is in the Mertens regime. But the interval for a has length p, while u is only about p^{1/2} times logarithmic factors. A direct Selberg sieve with moduli supported on q≤u has level at most around u², and the fundamental-lemma parameter \(\log D/\log u\) is only bounded (roughly 2, up to log corrections). It does not justify r growing like log p. Fixed r leaves the factor p^{1/r} in the maximum-fiber estimate; allowing r to grow invalidates the fixed-dimension sieve constants and level argument.

Thus the transpose is an exact and promising reformulation, but a growing-dimension, near-square-root-level sieve theorem is still needed. No such theorem has been established here.

Classification: D89 WX provider candidate; not a closure.

## 12. CORRECTION: endpoint windows

The k-range for \(a+kp\in[1,y]\) depends on the representative a∈[0,p). Therefore the unrestricted moment identity must not be written with a single a-independent \(\mathcal K_p\). Use complete p-blocks with fixed k-windows, then isolate the final partial block. This boundary decomposition is exact and costs at most one partial block of length p; its contribution must be retained in any aggregate estimate.

## 13. Pre-Lean decision

Do not write or import D84 Lean source yet. The finite D84 theorem is straightforward once the exact two-point CRT lemma is formalized, but it does not advance the open multi-occupancy estimate. The next meaningful source-level Lean module should wait until D89 has a paper-level upper bound with a stated range and error.

Static preparation only: no Lean/Lake/kernel execution, no CI submission, no evidence promotion.


## 14. D88 endpoint correction — exact complete-block decomposition

Fix a prime p≤y and write

\[
y+1=Kp+r,\qquad 0\le r<p.
\]

For each residue representative a∈{0,...,p-1}, the integers in [1,y] congruent to a modulo p are exactly a+kp with admissible k.

The common complete k-window is

\[
J_p=\{1,\ldots,K-1\}.
\]

Indeed, for every a∈[0,p-1] and k∈J_p,

\[
1\le kp\le a+kp\le (k+1)p-1\le Kp-1\le y.
\]

All remaining valid points occur in at most two boundary positions:
- k=0, possible only for a≥1;
- k=K, possible only for a≤r-1.

Therefore, if T_p(a) is the full fiber size and T_p^∘(a) counts only k∈J_p, then

\[
T_p^\circ(a)\le T_p(a)\le T_p^\circ(a)+2.
\]

This is an exact decomposition, not an asymptotic boundary estimate.

For each r-element subset \(A\subseteq J_p\), define

\[
G_{p,A}=\{a\in\{0,\ldots,p-1\}:
a+kp\in S\text{ for every }k\in A\}.
\]

Then the fixed-window moment identity is exactly

\[
\boxed{
\sum_{a=0}^{p-1}\binom{T_p^\circ(a)}r
=
\sum_{\substack{A\subseteq J_p\\|A|=r}}|G_{p,A}|.
}
\]

For every prime q≤u, the condition \(a+kp\in S\) forbids the residue

\[
a\equiv a_q-kp\pmod q.
\]

Let \(\nu_q(A)\) be the number of distinct residues among these values as k ranges over A. Then

\[
|G_{p,A}|
\le
\#\{0\le a<p:
a\text{ avoids }\nu_q(A)\text{ forbidden classes mod every }q\le u\}.
\]

If q>|J_p|, the k values are distinct modulo q, and p is invertible modulo q, so \(\nu_q(A)=r\). In particular this holds for all q>L_p where \(L_p=|J_p|\).

This is the canonical finite high-moment formulation. It removes the previous ambiguity about the k-window and makes the boundary cost exactly 2.

## 15. D90 — fixed-window high-moment receiver

A sufficient theorem for the D12 large-prime stage would be a uniform estimate for all p∈(u,x], all r-element A⊆J_p, and all prior residue assignments:

\[
|G_{p,A}|
\le
\mathcal U(p,r,L_p,u),
\]

where \(\mathcal U\) exploits the r distinct forbidden classes for every q>L_p and is strong enough that the resulting moment bound implies

\[
\max_{a\bmod p}T_p(a)
\le
\frac{y}{p(\log y)^2}\,\operatorname{polyloglog}(x)
\]

or, more directly, that the sum of the selected adversarial fibers over p is below the available survivor margin.

The exact moment inequality gives

\[
\binom{\max_a T_p^\circ(a)}r
\le
\sum_{a\bmod p}\binom{T_p^\circ(a)}r
=
\sum_{|A|=r}|G_{p,A}|.
\]

Thus any valid upper bound on the right controls the maximum fiber. Add 2 for the two boundary blocks.

The missing input is a uniform upper-bound sieve for the parameter a in an interval of length p with r forbidden residues modulo each q in a range extending past L_p. Fixed-dimensional sieve estimates do not immediately allow r to grow with p, and fixed r leaves a factor p^(1/r) after taking the r-th root.

D90 is a receiver specification, not a proved theorem.

## 16. PRELEAN decision

The exact fixed-window identity is now ready for a future Lean module, but formalizing it does not advance arithmetic closure by itself. Do not write the module until D90 has a proved analytic bound with explicit parameter range, level, and remainder.

No local Lean/Lake/kernel execution. No CI submission. No evidence promotion.
