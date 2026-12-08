# Affine correlation non-vanishing implies Dickson

**Status:** `_uncompiled` proof sketch; no new Lean theorem has been added or checked.  
**Branch:** `main`  
**Tier:** B-Tier research reduction  
**Scope:** finite positive-slope affine systems over $\mathbb N$  
**Dependency:** the existing V32 affine prime-power contamination estimate  
**Not claimed:** a proof of the non-vanishing hypothesis, Dickson, Hardy--Littlewood, or Twin Prime.

## 1. Proposed intermediate hypothesis

Let $S$ be a finite affine system, with forms
$$
L(n)=a_Ln+b_L,\qquad a_L,b_L\in\mathbb N,
$$
and suppose $S$ is eligible: it is nonempty, every slope is positive, and it has no local prime obstruction.

Write
$$
W_S(X):=\sum_{1\le n\le X}\prod_{L\in S}\Lambda(L(n)).
$$
All summands are nonnegative.

Define **positive upper correlation mass** by
$$
\operatorname{PNV}(S):\quad
\exists\delta_S>0\;\forall N\in\mathbb N\;
\exists X\ge\max\{N,1\}:
\quad W_S(X)\ge\delta_S X.
\tag{PNV}
$$
The proposed global hypothesis is
$$
\boxed{
\operatorname{AFFINE\_CORRELATION\_NONVANISHING}
\Longleftrightarrow
\forall S\text{ eligible},\;\operatorname{PNV}(S).
}
$$

Since $W_S(X)/X\ge0$ for $X\ge1$, this is the precise cofinal form of
$$
\limsup_{X\to\infty}\frac{W_S(X)}X>0.
$$
It is weaker than convergence to a positive constant. In particular, it does not assert the Hardy--Littlewood asymptotic or identify the limsup with the singular series.

## 2. Exact prime / prime-power decomposition

For $1\le n\le X$, split the Mangoldt product according to whether all affine values are ordinary primes:
$$
P_S(X):=
\sum_{1\le n\le X}
\mathbf 1_{S.\mathrm{PrimePatternAt}(n)}
\prod_{L\in S}\Lambda(L(n)),
$$
$$
C_S(X):=
\sum_{1\le n\le X}
\mathbf 1_{\neg S.\mathrm{PrimePatternAt}(n)}
\prod_{L\in S}\Lambda(L(n)).
$$
Then the finite partition is exact:
$$
\boxed{W_S(X)=P_S(X)+C_S(X).}
\tag{1}
$$
Both terms are nonnegative.

The $P_S$ term is supported only on actual simultaneous-prime points. The term $C_S$ includes every contribution for which at least one coordinate is not an ordinary prime; in particular, it includes prime powers.

## 3. Existing V32 input: contamination is sublinear

The existing theorem
`NATIVE_AFFINE_CONTAMINATION_VANISHES`
in `MasterPackage/AffinePrimePowerNativeBoundV32.lean` establishes, for every fixed $S$ with positive slopes,
$$
\boxed{\frac{C_S(X)}X\longrightarrow0.}
\tag{2}
$$

The source proof uses the unconditional Chebyshev remainder
$$
\psi(Y)-\theta(Y)\ll\sqrt Y,
$$
injectivity of each positive-slope affine map, and the bound
$$
\Lambda(m)\le\log Y\qquad(1\le m\le Y).
$$
For a fixed finite system, an envelope $Y\asymp_S X$ bounds all affine values. The resulting contamination estimate is
$$
C_S(X)\ll_S (\log X)^{|S|-1}\sqrt X=o(X).
$$
This estimate is unconditional and does not use RH, AHVRPNT, Hardy--Littlewood, or Twin Prime.

The V32 source also contains the exact finite decomposition and the stronger, already stated implication `POSITIVE_CORRELATION_TO_COFINAL_PATTERN`, whose hypothesis is convergence of $W_S(X)/X$ to a specified $\sigma>0$. The present sketch aims to weaken that hypothesis to (PNV).

**Evidence boundary:** V32 contamination is part of the existing V33 native work-check dependency chain. That historical work pass is not a new verification of the theorem proposed below. See the [V33 native audit](https://github.com/randogelist/attack-on-stokes/blob/main/sieg-und-heil/MasterPackage/CurrentTopDownAuditV33.lean).

## 4. Proposed implication

> **Proposed theorem — positive upper correlation mass implies Dickson.**
>
> If every eligible finite positive-slope affine system satisfies (PNV), then every such system takes simultaneous prime values arbitrarily far out:
> $$
> \boxed{
> \operatorname{AFFINE\_CORRELATION\_NONVANISHING}
> \Longrightarrow
> \operatorname{DicksonConjecture}.
> }
> $$

### Proof sketch for one fixed eligible system

Fix $S$, and let $\delta>0$ be supplied by (PNV). Given any requested lower radius $R$, suppose for contradiction that there is no simultaneous-prime point at or beyond $R$:
$$
\forall n\ge R,\quad
\neg S.\mathrm{PrimePatternAt}(n).
\tag{3}
$$

By the definition of $P_S$, condition (3) means that no terms beyond $R-1$ contribute to prime-pattern mass. Hence
$$
P_S(X)=P_S(R-1)
\qquad(X\ge\max\{R,1\}),
$$
so
$$
\frac{P_S(X)}X\longrightarrow0.
\tag{4}
$$

On the other hand, (PNV) gives arbitrarily large $X$ with
$$
\frac{W_S(X)}X\ge\delta.
$$
By (2), for all sufficiently large $X$,
$$
\frac{C_S(X)}X\le\frac\delta2.
$$
Taking arbitrarily large $X$ satisfying both bounds and using (1) yields
$$
\frac{P_S(X)}X
=
\frac{W_S(X)}X-\frac{C_S(X)}X
\ge\frac\delta2.
\tag{5}
$$
This contradicts (4). Therefore a simultaneous-prime point exists beyond every $R$, which is precisely the Dickson conclusion for $S$.

Since $S$ was arbitrary, the global implication follows.

## 5. Formalization plan and published source candidates

The bridge is being developed independently of V34 in three source modules. All
retain the `_uncompiled` marker:

1. `AffineCorrelationNonvanishingDefinitions_uncompiled.lean`
   introduces `PositiveUpperCorrelationMass` and
   `AFFINE_CORRELATION_NONVANISHING`. It also records that a positive
   normalized-correlation limit implies this weaker upper-mass condition.

2. `AffineCorrelationNonvanishingMassBridge_uncompiled.lean`
   combines the V32 contamination limit with (PNV) and proves cofinal
   positive prime-only mass:
   $$
   \\forall N\\;\\exists X\\ge N:\\quad P_S(X)/X\\ge\\delta_S/2.
   $$

3. `AffineCorrelationNonvanishingDickson_uncompiled.lean`
   proves stabilization of prime-only mass under a hypothetical bounded
   support, derives the contradiction, and assembles
   `NONVANISHING_TO_DICKSON`.

A single entrypoint, `CurrentTopDownAuditAffineCorrelationNonvanishing_uncompiled.lean`, imports the final module and `#check`s / prints the axiom dependencies of the full chain. It is the intended future native work-check target.

These files are source candidates only. Their exact Lean targets have not been
submitted to a native E worker, and no compilation or kernel evidence is
claimed.

Do not replace (PNV) by a positive-limit hypothesis: that would simply reuse
the stronger existing V32 corollary and lose the point of this reduction.


## 6. Consequences and limits

The implication gives
$$
\operatorname{PNV}\Longrightarrow\operatorname{Dickson}
\Longrightarrow\operatorname{TwinPrime},
$$
where the second implication is the specialization to the two forms $n$ and $n+2$.

The specialization of (PNV) to that pair is itself a major unproved arithmetic statement. This reduction does not make it easy, and it does not establish it.

For comparison, the full affine Hardy--Littlewood assertion supplies
$$
\frac{W_S(X)}X\longrightarrow\mathfrak S(S)>0
$$
for eligible $S$, which implies (PNV) once positivity of the singular series is available. The converse is not claimed.

## 7. Evidence ledger

| Item | Status |
|---|---|
| Exact finite weighted-mass partition | Existing V31 source |
| Prime-power contamination is $o(X)$ | Existing V32 theorem; included in V33 work-check dependency chain |
| Positive-limit correlation implies cofinal prime patterns | Existing V32 theorem |
| Positive-limsup / (PNV) implies cofinal prime patterns | Mathematical proof sketched here; new Lean target not implemented |
| (PNV) for every eligible affine system | Open obligation; not proved |
| Dickson / Twin Prime | Not proved |

All future Lean files for this target must retain the `_uncompiled` marker until the exact native E-worker target has a matching result. A source publication, a prepared proof, or a conditional implication is not a native work pass or final certification.
