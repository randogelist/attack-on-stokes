# Royal Court symmetry classes and the continuum function

For every infinite cardinal $\kappa$, the order of Royal Court symmetry classes
$R_\kappa$ determines $2^\kappa$. Count the classes below each class, including
the class itself, and take the largest count.

$$
\boxed{\max_{x\in R_\kappa}\lvert\downarrow x\rvert=2^\kappa}
\qquad
\lvert R_\kappa\rvert=2^{2^\kappa}.
$$

For countably many coordinates, **a chain of type $\omega_2$ always exists.
A chain of type $\omega_2+1$ exists exactly when CH fails.**

Both [continuum recovery](RoyalCourtContinuum/main.lean) and
[universal projection](RoyalCourtContinuum/Projection/main.lean) passed
[native Lean review](#native-review). The results use classical Mathlib
and assume neither CH nor GCH. They apply to singular as well as regular
infinite cardinals, within each Lean universe.

[Order invariants](#unconditional-order-invariants) ·
[CH](#ch-on-countably-many-coordinates) ·
[Local GCH](#local-gch-and-finite-tests) ·
[Global GCH](#global-gch-and-universal-projection) ·
[Lean index](#lean-entry-points)

## What the order compares

Let $X$ have cardinality $\kappa$. A [normalized coloring](RoyalCourtContinuum/Spine/Color.lean)
assigns a bit to every subset of $X$, assigns zero to the empty set, and
preserves mixed triples. If the three membership bits take both values at
every coordinate, the three output bits must also take both values.

Each normalized admissible coloring is evaluation at a unique ultrafilter $U$ on $X$. Its bit on
$A$ is one exactly when $A\in U$. Two colorings represent the same
[symmetry class](RoyalCourtContinuum/Spine/Symmetry.lean) exactly when a
permutation of the coordinates carries one to the other. The
[order on classes](RoyalCourtContinuum/Spine/Court.lean) is the
Rudin–Keisler order modulo mutual reducibility.

$$
[U]\le [V]\iff \exists f\colon X\to X,\quad f_{*}V=U,
\qquad A\in f_{*}V\iff f^{-1}(A)\in V.
$$

One ingredient is [fixed-point rigidity](RoyalCourtContinuum/Spine/Fixed.lean).
If $f_{*}U=U$, then $\{x:f(x)=x\}\in U$. This lets the proof turn mutual
reducibility into permutation equivalence.

## Unconditional order invariants

Write $\operatorname{ord}(\mu)$ for the initial ordinal of a cardinal $\mu$.
Throughout, $\hookrightarrow$ denotes an order embedding. A chain of type
$\alpha$ is a copy of the ordinal $\alpha$ with its usual order.
Cardinal successors use a superscript $+$, while $+1$ appends a last element
to an ordinal.

| Invariant of $R_\kappa$ | Exact value |
| --- | --- |
| Number of classes | $2^{2^\kappa}$ |
| Cofinality, the least size of a cofinal family | $2^{2^\kappa}$ |
| Greatest size of a principal lower cone | $2^\kappa$ |
| Least size of an unbounded family | $(2^\kappa)^+$ |
| Greatest order type of a well-ordered chain | $\operatorname{ord}((2^\kappa)^+)$ |

The [boundedness theorem](RoyalCourtContinuum/Spine/Bounds.lean) holds for
**every** family $B\subseteq R_\kappa$.

$$
B\text{ has an upper bound}\iff \lvert B\rvert\le 2^\kappa.
$$

Whenever this holds there is even a class strictly above every member of $B$.
The [chain spectrum](RoyalCourtContinuum/Spine/Chains.lean) follows by choosing
each new point strictly above all earlier points. This works through the
largest order type in the table. Adding a final point would put too many
predecessors in its lower cone. For every ordinal
$\alpha$ and cardinal $\mu$ the precise tests are

$$
\begin{aligned}
\alpha\hookrightarrow R_\kappa
&\iff \alpha\le\operatorname{ord}((2^\kappa)^+),\\
\operatorname{ord}(\mu)+1\hookrightarrow R_\kappa
&\iff \mu\le 2^\kappa.
\end{aligned}
$$

Thus both cone sizes and successor chains recover the continuum function.
The Lean definition `recoveredContinuum` takes the supremum of cone sizes.
The proof shows that this supremum is attained at every infinite cardinal
and establishes equality of functions on the infinite cardinals.

**Why the bound is sharp.** Each cone is covered by the $\kappa^\kappa=2^\kappa$
self-maps of $X$. Conversely, [independent coordinates](RoyalCourtContinuum/Spine/Coordinates.lean)
give a fixed family of maps $f_A\colon X\to X$ indexed by $A\subseteq X$.
For every assignment of ultrafilters $U_A$ there is a single ultrafilter
$V$ with $(f_A)_{*}V=U_A$ for all $A$. This
[simultaneous realization](RoyalCourtContinuum/Spine/Realization.lean)
bounds any family of at most $2^\kappa$ classes. Assigning just two distinct
principal ultrafilters independently already yields $2^{2^\kappa}$ possible
sources. A cofinal family and all its self-map images must cover them.

**Comparing Courts.** Any order embedding $R_\kappa\hookrightarrow R_\lambda$
forces $2^\kappa\le 2^\lambda$. An order isomorphism forces equality.
For fixed carriers, all coordinate injections $X\hookrightarrow I$ induce
the same [downward closed embedding](RoyalCourtContinuum/Spine/Support.lean).
Its image consists of classes with a representative containing a set of size
at most $\kappa$. Cone sizes are unchanged in the larger order. Thus one
ambient Court with its marked coordinate suborders recovers the continuum
function on the smaller infinite cardinals.

## CH on countably many coordinates

Put $\mathfrak c=2^{\aleph_0}$. The continuum hypothesis (CH) asserts
$\mathfrak c=\aleph_1$. The countable-coordinate Court has
$2^{\mathfrak c}$ classes and largest cone size $\mathfrak c$. Taking
$\mu=\aleph_2$ in the chain test gives

$$
\omega_2+1\hookrightarrow R_{\aleph_0}
\iff \aleph_2\le\mathfrak c
\iff \neg\mathrm{CH}.
$$

Each of the following statements is equivalent to **CH**.

- Every lower cone has size at most $\aleph_1$, and some cone attains it.
- Every family of $\aleph_2$ distinct classes is unbounded.
- The greatest well-ordered chain type is $\omega_2$.
- There is an $\aleph_1$-indexed family of finite-range maps
  $f_\xi\colon\mathbb N\to\mathbb N$ such that
  $\forall A\subseteq\mathbb N\,\exists\xi<\omega_1,\ f_\xi^{-1}(A)=A$.

The last condition says that each binary coloring is preserved by at least
one map in the family. To see the count, a set fixed by preimage is determined
by its intersection with the finite range. Each map therefore fixes only
finitely many sets. Conversely, for a given $A$, choose a representative
of each nonempty side of the partition into $A$ and its complement. Mapping
each point to its representative fixes $A$ with at most two output values.
Under CH there are just $\aleph_1$ subsets to cover.

### Prescribing a full history

The separate [RoyalCourtHistory theorem](../RoyalCourtHistory/RoyalCourtHistory/CH/main.lean)
concerns a coherent history $s$ indexed by a linear order of cofinality
$\aleph_1$. Let $H(s)$ consist of classes whose proper right factors are
exactly the range of $s$. In this suborder the same chain spectrum holds.

$$
\alpha\hookrightarrow H(s)\iff \alpha\le\operatorname{ord}(\mathfrak c^+).
$$

In particular, $\omega_2$ always embeds in $H(s)$ and $\omega_2+1$ embeds
exactly under $\neg\mathrm{CH}$. The
[full-history embedding theorem](../RoyalCourtHistory/RoyalCourtHistory/SymmetryCopies.lean)
places $2^{\mathfrak c}$ pairwise disjoint cofinal copies of the countable
Court in $H(s)$ strictly above a given family $B$ of countable-coordinate classes
exactly when $\lvert B\rvert\le\mathfrak c$. These statements use the
countable history package. The arbitrary-cardinal results here concern the whole Court.

## Local GCH and finite tests

The generalized continuum hypothesis (GCH) asserts $2^\kappa=\kappa^+$
for every infinite $\kappa$. At a fixed $\kappa$, the initial ordinal of
$\kappa^{++}$ always embeds in $R_\kappa$. The exact local test asks
whether a chain with one more last element exists.

$$
\boxed{2^\kappa=\kappa^+
\iff \operatorname{ord}(\kappa^{++})+1\not\hookrightarrow R_\kappa.}
$$

To compare this with projection, take an infinite index set $I$ of size
$\lambda$. A projection chooses one ultrafilter $V$ on $I$ and a table
of outputs $q_i(U)\in X$ for each index $i$ and target ultrafilter $U$ on
$X$. It must satisfy $(i\mapsto q_i(U))_{*}V=U$ for every $U$.
A set of indices is **large** if it belongs to $V$.

| Existence question | Exact condition |
| --- | --- |
| [Ordinary projection](RoyalCourtContinuum/Projection/Spine/Universal.lean), for $\kappa\le\lambda$ | $2^{2^\kappa}\le 2^\lambda$ |
| [Pointwise projection](RoyalCourtContinuum/Projection/Spine/Pointwise.lean) with finite range for each row $q_i$, for $\kappa\le\lambda$ | $2^{2^\kappa}\le 2^\lambda$ |
| [Finite-test projection](RoyalCourtContinuum/Projection/Spine/Separation.lean), where each row depends on finitely many answers to $A\in U$ | $2^\kappa\le\lambda$ |
| [Coherent sampling](RoyalCourtContinuum/Projection/Spine/Sampling.lean) with finite-range rows and simultaneous correctness | $2^\kappa\le\lambda$ |
| [Finite cover](RoyalCourtContinuum/Projection/Spine/Regularity.lean) by finite-range self-maps of $X$, indexed by $I$ | $2^\kappa\le\lambda$ |

In a finite cover, every subset is fixed by preimage under at least one map.
The last three conditions are equivalent to **local GCH** when
$\lambda=\kappa^+$. At $\kappa=\aleph_0$ these give three tests for CH
using $\aleph_1$ indices. For any infinite $\lambda$, each holds exactly
when every lower cone in $R_\kappa$ has size at most $\lambda$, or equivalently when
$\operatorname{ord}(\lambda^+)+1$ fails to embed.

The quantifiers explain the different thresholds. For ordinary projection,
the large set of correct indices may depend on both $A$ and $U$. Finite
range alone preserves this existence criterion, possibly with a different
source $V$. For coherent sampling, each $A\subseteq X$ must have one large
set of indices on which **all** targets receive the correct answer.

$$
\forall A\subseteq X,\quad
\{i\in I:\forall U\in\operatorname{Ult}(X),\,
  (q_i(U)\in A\iff A\in U)\}\in V.
$$

For a **fixed** $V$, coherent sampling is equivalent to either of the
following conditions.

- There are finite lists $t_i$ of subsets of $X$ such that each $A\subseteq X$
  belongs to $t_i$ on a large set of indices.
- There are finite-range self-maps $f_i$ of $X$ such that each $A\subseteq X$
  satisfies $f_i^{-1}(A)=A$ on a large set of indices.

Either condition makes $V$ universal. Even separating all ultrafilters
by finite lists of tests requires at least $2^\kappa$ lists. At this
threshold the construction achieves both finite dependence and simultaneous
correctness. On each finite list, return a representative of the cell
selected by the ultrafilter.

## Global GCH and universal projection

Write $B_\kappa$ for the following assertion. A single ultrafilter on
$\kappa^+$ projects onto every ultrafilter on $\kappa$.

$$
B_\kappa\iff
\exists V\in\operatorname{Ult}(\kappa^+)\quad
\forall U\in\operatorname{Ult}(\kappa)\quad
\exists f\colon\kappa^+\to\kappa,\quad f_{*}V=U.
$$

Equivalently, the canonical copy of $R_\kappa$ is bounded above in
$R_{\kappa^+}$. Its size is $2^{2^\kappa}$ and the larger Court bounds
families of size at most $2^{\kappa^+}$. Since $\kappa^+\le 2^\kappa$,
monotonicity gives the reverse inequality. Thus the exact one-step test is

$$
B_\kappa\iff 2^{2^\kappa}=2^{\kappa^+}.
$$

**Two adjacent projections force local GCH.** If $B_\kappa$ holds and
$2^\kappa>\kappa^+$, then $\kappa^{++}\le 2^\kappa$. Hence

$$
2^{\kappa^+}\le 2^{\kappa^{++}}\le 2^{2^\kappa}=2^{\kappa^+}.
$$

This plateau rules out $B_{\kappa^+}$ by Cantor's theorem. In Court terms,
if $B_\kappa$ holds and the chain of type $\operatorname{ord}(\kappa^{++})+1$
exists, finite-range pointwise projection still exists, finite-test projection
fails, and ordinary projection fails at the next step.
Thus $B_\kappa$ and $B_{\kappa^+}$ together imply $2^\kappa=\kappa^+$.
Conversely, $2^\kappa=\kappa^+$ immediately implies $B_\kappa$.
Combining these facts gives two global tests.

$$
\begin{aligned}
\mathrm{GCH}
&\iff \forall\kappa\ge\aleph_0,\quad B_\kappa\\
&\iff \forall\kappa\ge\aleph_0,\quad
  \operatorname{ord}(\kappa^{++})+1\not\hookrightarrow R_\kappa.
\end{aligned}
$$

There are also restrictions on witnesses. For $\lambda\ge\kappa$, every
large set in a universal source has size strictly greater than $\kappa$.
In particular, at $\lambda=\kappa^+$ every universal source is uniform.
If one universal source exists, a universal class can be chosen strictly
above any prescribed family of at most $2^\lambda$ classes of $R_\lambda$.

**Logical scope.** The equivalences hold without choosing a value for the
continuum. Together with the classical independence results for CH and GCH,
they transfer relative independence over ZFC to the corresponding order
and projection statements, assuming ZFC is consistent. The forcing and
consistency arguments are external to these Lean developments.

## Lean entry points

The root import `RoyalCourtContinuum` exposes the base results.
Import the projection module for both layers.

```lean
import RoyalCourtContinuum.Projection.main

open RoyalCourtContinuum

#check ROYAL_COURT_CONTINUUM_FUNCTION_RECOVERY
#check ROYAL_COURT_CH_IFF_FINITE_COVER
#check ROYAL_COURT_GCH
#check ROYAL_COURT_UNIVERSAL_PROJECTION_IFF_GCH
```

The index lists all 32 public `ROYAL_COURT_` theorems with the common prefix
omitted. Auxiliary projection definitions are in `RoyalCourtContinuum.Projection`.

| Source | Theorem suffixes |
| --- | --- |
| [Color](RoyalCourtContinuum/Spine/Color.lean) and [Symmetry](RoyalCourtContinuum/Spine/Symmetry.lean) | `ULTRAFILTER_CLASSIFICATION`, `PERMUTATION_IFF` |
| [Realization](RoyalCourtContinuum/Spine/Realization.lean) | `SIMULTANEOUS_PROJECTIONS` |
| [Bounds](RoyalCourtContinuum/Spine/Bounds.lean) | `CARDINALITY`, `COFINALITY`, `BOUNDED_IFF` |
| [Chains](RoyalCourtContinuum/Spine/Chains.lean) | `CHAIN_SPECTRUM`, `SUCCESSOR_CHAIN_IFF`, `DOUBLE_SUCCESSOR_CHAIN`, `GCH_AT`, `GCH` |
| [Recovery](RoyalCourtContinuum/main.lean) | `CONTINUUM_FUNCTION_RECOVERY`, `RECOVERY_AT`, `CONTINUUM_FUNCTION_EQ`, `CHAIN_RECOVERY`, `LEAST_UNBOUNDED` |
| [Order comparison](RoyalCourtContinuum/main.lean) | `EMBEDDING_BOUND`, `ISOMORPHISM_INVARIANT`, `RECOVERY_INSIDE` |
| [Projection](RoyalCourtContinuum/Projection/main.lean) | `PROJECTION_AT`, `FINITE_POINTWISE_AT`, `ADJACENT_PROJECTIONS`, `UNIVERSAL_PROJECTION_IFF_GCH`, `PROJECTION_OBSTRUCTION` |
| [Sampling](RoyalCourtContinuum/Projection/main.lean) | `REGULAR_SAMPLING`, `SAMPLING_THRESHOLD`, `WINDOW_IFF_NO_EXTRA_POINT` |
| [Local GCH](RoyalCourtContinuum/Projection/main.lean) | `LOCAL_GCH_IFF_SAMPLING`, `LOCAL_GCH_IFF_WINDOW`, `LOCAL_GCH_IFF_FINITE_COVER` |
| [Countable case](RoyalCourtContinuum/Projection/main.lean) | `CH_IFF_FINITE_COVER`, `FINITE_COVER_IFF_NO_OMEGA_TWO_PLUS_ONE` |

## Native review

Both named targets finished on Leaner 3 with exit code 0 on 28 December 2026.
The project pins [Lean 4.33.0](lean-toolchain) and
[Mathlib](lakefile.toml) at `db584cd6d46c92f209a44c0f1c829460d327499d`.

| Reviewed source | Target | Examples | Axiom reports | Private CI receipt |
| --- | --- | ---: | ---: | --- |
| [Continuum r2](https://github.com/randogelist/attack-on-stokes/tree/1f978ea8fb89399b48d3ef2711903cf9233c8daa/RoyalCourtContinuum) | [`+RoyalCourtContinuum.Review:leanArts`](RoyalCourtContinuum/Review.lean) | 13 | 27 | [PASS](https://github.com/randogelist/test/actions/runs/52330226864/job/161847323244) |
| [Projection r1](https://github.com/randogelist/attack-on-stokes/tree/4db9fb0f3031c70a643b3da195be03360ad9f229/RoyalCourtContinuum) | [`+RoyalCourtContinuum.Projection.Review:leanArts`](RoyalCourtContinuum/Projection/Review.lean) | 12 | 46 | [PASS](https://github.com/randogelist/test/actions/runs/52339247945/job/161878141446) |

The reported axioms are `propext`, `Classical.choice` and `Quot.sound`.
The projection review covers all 13 new public endpoints. These receipts
record native work checks of the linked source revisions. Final certification,
database admission and binary publication are separate stages.

The [earlier continuum r1 build](https://github.com/randogelist/test/actions/runs/52328399933/job/161840977090)
failed during elaboration in `Fixed` and `Realization`. Continuum r2 resolved
those errors. The two reviews above concern the whole Court and its
projections. Neither target imports `RoyalCourtHistory`.
