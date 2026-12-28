# How many consecutive power sums suffice?

Lean checked the three sharp block widths below. The setting is a finite tuple of complex numbers, such as a tuple of Satake parameters at one unramified place. These results concern the local test. Applying it globally still requires an arithmetic source for the bound.

| Task | Assumption | Smallest width that works for every tuple | Rank 6 |
|---|---|---:|---:|
| Detect whether all radii equal one | Product of the radii equals one | $n-1$ | 5 |
| Same test | Radii can be paired with reciprocals | $\lfloor n/2\rfloor$ | 3 |
| Recover each radius at every starting index | Even under unit product | $n$ | 6 |

[Optimal.lean](Optimal.lean) gives each answer as a necessary and sufficient condition on the width. [Optimal.log](Optimal.log) records the source hashes, build order and all 14 axiom checks. The two detection results include rank one, where the assumptions already force temperedness. Recovery is for positive rank.

## The exact test

Write $P(k)=\sum_{i=1}^{n}z_i^k$. For every $R>1$, require a constant $C_R$ such that for every $N$ there exists $k\ge N$ with

$$
 |P(k+j)|\le C_R R^{k+j}\qquad (0\le j<d).
$$

The start $k$ may depend on $R$ and $N$. The constant may depend on $R$ and the tuple. It must work at all chosen starts.

The [power-sum submission](https://github.com/lefttosolve2/open-math-agents/pull/362987) controls all powers. [PR 359020](https://github.com/lefttosolve2/open-math-agents/pull/359020) by @winsid96 uses a fixed cutoff and a count of large entries under reciprocal pairing. It supplies the finite-difference and counting arguments adapted here. Its two local hypotheses still require proof for the actual automorphic family.

[Blocks.lean](Blocks.lean) gives the more precise radius test. For a fixed $R>0$, take $d$ at least the number of **distinct** parameter values of modulus larger than $R$. A bound on arbitrarily late blocks is then equivalent to every radius being at most $R$. Group equal values, divide by $R$, and discard the bounded contribution of the small terms. Replacing the sum $f(k)$ by $f(k+1)-b f(k)$ removes the entire group at $b$ and uses one sample. The last growing term exceeds every fixed cutoff. Unit product permits at most $n-1$ expanding entries. Reciprocal pairing permits at most $\lfloor n/2\rfloor$.

[Sharpness.lean](Sharpness.lean) constructs the matching counterexamples. With $m=n-1$, put $m$ equally spaced parameters on the circle of radius two and add $2^{-m}$. The expanding parameters cancel unless $m$ divides the exponent. Thus arbitrarily late blocks of $m-1$ terms are bounded by one. For reciprocal pairs take two regular $m$-gons of radii two and one half with $m=\lfloor n/2\rfloor$, adding a single one in odd rank. The examples also defeat every smaller width in the fixed-cutoff sparse test. They are algebraic tuples. No automorphic realization is claimed.

## WA03a on the project contract

[ProjectRecovery.lean](ProjectRecovery.lean) imports the actual project module **RamanujansPackage.Spine.Contracts**. Its theorem **RamanujansPackage.BlockProof.WA03a** proves [SatakeBlockRecovery](https://github.com/randogelist/attack-on-stokes/blob/04e1c12fb487a74702da34c9b40a2cc33bc39020/Ramanujans_package/RamanujansPackage/Spine/Contracts.lean#L99-L109) for every RSFamily. The [literature wrapper](https://github.com/randogelist/attack-on-stokes/blob/04e1c12fb487a74702da34c9b40a2cc33bc39020/Ramanujans_package/RamanujansPackage/Spine/Literature/DerivedInputs.lean#L34-L37) lists this statement as an axiom. This archive contains the proof separately. The repository wrapper is unchanged.

Let $V$ be the set of distinct complex parameter values. One valid choice is

$$
d=|V|,\qquad A=\max_{a\in V}\left(\prod_{b\in V\setminus\{a\}}
       \frac{1+|b|}{|a-b|}\right)^2 .
$$

For every starting exponent $k$ and index $i$, some $0\le r<d$ satisfies $|z_i|^{2k}\le A|P(k+r)|^2$. The offset may depend on $i$ and $k$. The constant is an explicit upper bound, with no optimality claim. A regular $n$-gon of unit roots has zero traces at exponents $1,\ldots,n-1$, forcing the worst-case width $n$ for this stronger requirement.

The project check used Lean 4.33.0 with the [cached module and SHA-256 recorded here](ProjectRecovery.log). [Recovery.lean](Recovery.lean) is the independent Mathlib version with definitions extracted from the project. All reported dependencies are propext, Classical.choice and Quot.sound. The recorded check used cached imports. The log omits the local cache directory and retains the module digest.

## Reproduction and proof size

The portable Mathlib files use Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Compile Blocks, Sharpness and Recovery before Optimal. ProjectRecovery requires the project's 4.33.0 imports. The [matched comparison](Metrics.md) measures the proof terms from [the earlier submission comparison](README.md). Direct inequalities reduce the helper from 1,562 to 324 distinct expression nodes and the four local proofs from 6,745 to 6,161. Imported proof bodies are excluded. [Upstream license](LICENSE-OMA.txt).
