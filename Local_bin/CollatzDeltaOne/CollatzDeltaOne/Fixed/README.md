# Fixed target 1 in the ordinary Collatz map

The target stays equal to 1 as the cutoff grows. Write $N(X)$ for the number
of positive starts $n\le X$ whose ordinary orbit ever reaches 1. A start
counts once. The project function `DensityCounts.count` uses an exclusive
cutoff, so `share X` uses $X+1$ in the count and $X$ in the denominator.

## Statements in the Lean source

These are the statements under test. Native results appear below.

| Declaration in `CollatzDeltaOne.Fixed` | Conclusion | Extra hypothesis |
|---|---|---|
| [`limits`](main.lean) | $N(X)/X\to\delta_1$ and the failure share tends to $1-\delta_1$, with $0\le\delta_1\le1$ | None. Depends on `prefix_limit` |
| [`main`](main.lean) | $0<\delta_1\le1$ | `PositiveLower (Predecessor 1)` at this one target |
| [`one_iff`](main.lean) | $\delta_1=1$ iff ordinary Collatz holds | `PredecessorDensity` for every positive target prime to 3 |
| [`explicit_iff_finite`](main.lean) | The explicit lower bound is equivalent to `WitnessFloor lower` | None. The finite test has a horizon for each chosen cutoff and tolerance |
| [`of_single_interval`](Spine/Cert.lean) | Positive natural density | `ShellBound C` and a strict finite interval inequality for that same $C$ |
| [`delta_gt_twentieth`](Anchor.lean) | $\delta_1>1/20$ | `DropBound` below |

The fixed target has no imports of `Steering` or `Window`. The separate
[explicit bound](../main.lean) still takes `RowBound` and `RankComparison`.
The conditional statements do not establish either arithmetic input or
the value $\delta_1=1$.

## The signed sum and a sufficient test

Let $H(X)$ be the sum of $1/n$ over the successful starts through $X$.
The [crossing identity](../Spine/Crossing.lean) gives

$$
2D(3Y)=\bigl(H(2Y)-H(Y)\bigr)-\bigl(H(3Y)-H(2Y)\bigr),
\qquad D(b)=\text{Inverse.signed}(b).
$$

All 43 starts in $44,\ldots,86$ reach 1. Bounding the upper interval by
all starts gives the [finite estimate](Spine/Anchor.lean)

$$
2D(129)\ \ge\ \sum_{n=44}^{86}\frac1n-\sum_{n=87}^{129}\frac1n
\ >\ \frac{17}{60}.
$$

Put $b_k=129\cdot2^k$. The remaining **one-sided** hypothesis `DropBound` is

$$
\forall k\ge0,\qquad D(b_k)-D(b_{k+1})\le\frac{13}{(k+8)^3}.
$$

It allows arbitrary increases. The bound telescopes since
$13/(m+1)^3\le13/(2m^2)-13/(2(m+1)^2)$ for $m\ge7$.
Hence the total allowed decrease from the first cutoff is at most $13/98$.
The [limit identity](main.lean) gives $D(b_k)\to\delta_1\log(4/3)/2$.
Using $\log(4/3)\le1/3$ yields $\delta_1>53/980>1/20$.
Consequently a density at most $1/20$ would force at least one violation.

The [general remainder](Spine/Shell.lean) uses an absolute cubic estimate
over subintervals of dyadic shells and gives
$|D(b)-\delta_1\log(4/3)/2|\le C/(2m^2)$ for $m\ge4$ and $b\ge 2^m$.
Existence of some $C$ gives no numerical bound such as $C\le13$.

## Native work checks

| Source | Leaner 02 result |
|---|---|
| [r1](https://github.com/randogelist/attack-on-stokes/commit/2d6d04cec3e661dddf3270f2aff3e2b771e40f8c) | [Exit 1](https://github.com/randogelist/test/actions/runs/52801978750/job/163441662559). `Basin` and `Finite` built. `Scale` failed. |
| [r2](https://github.com/randogelist/attack-on-stokes/commit/ca70b6d970f0829efe2701873ce8b2fb8f41239c) | [Exit 1](https://github.com/randogelist/test/actions/runs/52802700519/job/163444185790). `Shell` and `Cert` built. `Attenuation` failed. |
| [r3](https://github.com/randogelist/attack-on-stokes/commit/52a46754da3f45922de5ecbd3d893f3fdf9e2af6) | [Assigned request](https://github.com/randogelist/test/actions/runs/52803423642/job/163446612608) for `+CollatzDeltaOne.Fixed.Anchor:leanArts`, which imports `Fixed.main` and the numerical estimate. |

Module results apply only to the listed source revisions. This index records
no final certification.
