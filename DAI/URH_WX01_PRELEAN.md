# WX-01 / WX-I01 · Hecke zeros at the same Grand point

**WX-01 remains open for the selected family.** The original cover and
the logarithmic derivative route have [revision-specific receipts](URH_WX_NATIVE.md).
The [finite coefficient tests](#finite-coefficient-tests-for-wx-01-and-wx-02)
passed the joint check at `ea608b24f7`. The [BX-15 grid tests](#grid-tests-for-wx-01)
passed the joint check at `a776f38708`. The new [finite local degree test](#full-strip-from-finite-local-degree)
extends the [Euler comparisons](#comparing-euler-logarithms-at-primes)
and [number-field place tests](#number-field-place-tests). The degree
modules passed the joint check at `46b0812e33`.
The [PreLean prefix](URH_WX01_PRELEAN_PREFIX.txt) maps all 29 modules
to their entry points and recorded checks.

The [task](URH_WX_TASKS/WX-01_Hecke_to_Grand.txt) and
[revision 5, §31](https://github.com/randogelist/attack-on-stokes/blob/6e0f87d96d5f6ff36fbdad0942490c03128d2d21/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4806-L4820)
require the same type. Write `F` for
[`TheEndOfRH.RHAxioms.selectedFamilies`](../The_end_of_rh/UniversalRH/AxiomaticContext.lean#L11-L17).

```lean
ZeroCover F.hecke.marked (grandMarked F.grand)
```

The [original endpoints](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHecke.lean)
and [logarithmic derivative comparisons](#matching-logarithmic-derivatives) share the namespace
`Secondgen.Admission.OddURH.WX01`. Each row gives a sufficient construction
of this argument.

| Declaration | What still has to be supplied for every selected Hecke object |
|---|---|
| `selected_local_cover realize` | A selected Grand datum and a `LocalCompletion` with the one-way mark identification below. Only the chosen objects need completions. |
| `selected_hecke_cover G liftL` | A `GlobalPLSIAdapter` for the selected Grand predicate and a `GammaLift` into some `G.data g`. Odd samples suffice for the series comparison. |
| `degree_one_cover E C realize` with `H := F.hecke` and `F := F.grand` | A degree-one arithmetic realization with the stated Euler factors, `ExactAutomorphicCoverage` and forward `HistoricalFamilyCoverage` into the selected Grand family. |
| `log_cover` at the selected families | A finite Grand logarithmic derivative comparison for each selected Hecke object. |
| `selected_log_cover prim other` | Comparisons for [translated primitive characters](#twisted-characters-and-the-remaining-points) and for the selected objects with zeros outside those marks. |
| `selected_finite_local_cover realize` | A chosen Grand datum, an entire centered function with one-way mark readout and a `FiniteGammaLift`. |
| `selected_finite_cover G S` | The shared adapter and chosen lifts with finite coefficient tests at arbitrarily large indices. |
| `selected_grid_cover G h` | A shared adapter and the fixed finite lists of (34.2) for each object and box. |
| `selected_approx_cover G h` | The same test with certified errors in both source and target readings. |
| `selected_cofinal_euler_cover h` | Euler comparisons at arbitrarily large exponent cutoffs. |
| `selected_euler_cover G h` | Euler comparisons, optionally stopping at primes and squares with exact source reflection on the left third. |
| `selected_residual_euler_cover G prim other` | Degree-one targets for primitive translates and Euler comparisons for the remaining objects. |
| `selected_place_cover G h` | A [place test](#number-field-place-tests) with two local traces and critical-line reality samples per selected object. |
| `selected_residual_place_cover G prim other` | Primitive translates as above and either cofinal comparisons or place tests for the remaining objects. |
| `selected_newton_cover h` | [Degree bounds and initial traces](#full-strip-from-finite-local-degree) for each selected object, with the corresponding labelled standards. |
| `selected_residual_newton_cover prim other` | Primitive translates and the finite local degree test for the remaining objects. |

## From a selected object to a witness

Fix $L$ and write $f(s)=F.\mathrm{hecke.value}(L,s)$ on $0<\Re s<1$.
Identify a normalized standard value $V$ there, allowing finitely many
omitted Euler factors. The exact hypothesis `OmitsFactors f V` is

$$
f(s)=V(s)E_L(s),\qquad
E_L(s)=\prod_{i\in S}(1-\alpha_i q_i^{-s}),\qquad q_i>1,\quad |\alpha_i|\le1.
$$

The indices label places, so norms may repeat. The empty product gives
literal equality. Since $|\alpha_iq_i^{-s}|\le q_i^{-\Re s}<1$,
`OmitsFactors.recover` gives $V(s)=E_L(s)^{-1}f(s)$ throughout the strip.
For a Dirichlet character modulo $N$, `conductor_model` uses the primitive
character at its actual conductor and the factors at $p\mid N$.
`character_lift` then needs the Grand expansions only for the primitive
characters, with matching coefficients at positive indices. This handles
imprimitive moduli under that input. It supplies no label for an arbitrary $L$.

**Arithmetic map.** Given a field $K$ and $\pi\in U.\mathrm{Cuspidal}(K,1)$
with $V=U.\mathrm{standardL}(K,1,\pi)$, take
$d=E.\mathrm{encode}(K,1,0<1,\pi)$ and $g=C.\mathrm{encode}(d)$.
[`E.exactL` and `C.preserveZero`](../langlands-assembly/LanglandsAssembly/GrandRHArithmeticSkeleton.lean#L350-L380)
take the strip inequalities and $V(\rho)=0$ to the selected mark at $\rho$.
The witness uses the original unitary character, including any norm twist.

**Local completion.** Alternatively choose $g$ and an entire centered
function $W$ whose zeros at $z=s-1/2$ in this strip imply
$F.\mathrm{grand.nontrivialZero}(g,s)$. Require $V$ holomorphic off one
possible point $p$ with $\Re p=1$. For sufficiently large $\Re z$ require
the [gamma expansion](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHGamma.lean#L20-L37)

$$
W(z)=B(z)P(s)V(s),\qquad B(z)=b(z)e^{az},\qquad
P(s)=\prod_k\Gamma_{\mathbb R}(s+\mu_k),\qquad \Re\mu_k\ge0,
$$

where $b$ is a polynomial and $a$ is real. To use the
[WX-04 normalization](URH_WX04_PRELEAN.md#2-the-standard-automorphic-case)
for a unitary character $\chi=\chi_0|\cdot|^{i\tau}$, put
$v=s+i\tau$, $V(s)=L(v,\chi_0)$ and $Q=|D_K|N\mathfrak f_{\chi_0}$.
With $\delta=1$ for trivial $\chi_0$ and zero otherwise, take
$a=(\log Q)/2$ and $b(z)=[v(1-v)]^\delta Q^{1/4+i\tau/2}/\Lambda_\chi(3)$
for $W(z)=\Lambda_\chi(s)/\Lambda_\chi(3)$.
The possible finite-part pole is $1-i\tau$.
This is the degree-one specialization of [Harcos–Thorner, §3.1](https://arxiv.org/pdf/2303.16889#page=6).
Include the twist in the archimedean shifts too. A complex gamma factor
at $w$ contributes two real gamma factors at $w,w+1$ by
[`Gammaℝ_mul_Gammaℝ_add_one`](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Analysis/SpecialFunctions/Gamma/Deligne.lean#L122).
These conventions describe data to identify in the selected family.

`completion_on_strip` continues $W(s-1/2)P(s)^{-1}=B(s-1/2)V(s)$
on $\mathbb C\setminus\{p\}$ by analytic uniqueness. Each reciprocal gamma
factor is entire. The product $P$ is finite and nonzero on the strip by
positivity of the shifted real parts. Consequently

$$
W(\rho-1/2)=\underbrace{B(\rho-1/2)P(\rho)E_L(\rho)^{-1}}_{u(\rho)} f(\rho).
$$

No cancellation of $b$ or $u$ occurs. The twist stays inside $V$ and the
completion. The mark is at $\rho$, including its original imaginary part.

## Using the existing Grand adapter

Given `G`, `liftL` chooses a single $g$ for $L$ and a `GammaExpansion`
with coefficients $a_n$. Supply a convergent ordinary Dirichlet series
for $V$ on $\Re s>1$ and exact equality of $LSeries(a,s)$ and $V(s)$ at
$s=3+2j$ for arbitrarily large $j$. `StandardSeries.right` discards initial
samples until both series converge. Applying
[`lseries_zero_of_frequent`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSparseIdentity.lean#L39-L50)
to the difference identifies all positive-index coefficients. This gives
the required right-half-plane identity without evaluating a divergent
series in the strip. `GammaLift.match_strip` now supplies the multiplier to
[`heckeCoverOfCompletion`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXProduct.lean#L70-L92).
Its use of `G.no_extra_zeros` and injectivity of centering recovers the
same $\rho$.

`selected_dedekind_cover` composes WX-02 with this cover by `ZeroCover.trans`.
`selected_providers` adds WX-02 and WX-03 to form the first argument of
[`selected_urh_of_images`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXImage.lean#L121-L134).
`selected_root` passes the result as `h1` to
[`selected_b_tier_root`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHBTier.lean#L52-L62),
retaining `h2` through `h7`.

## Comparing Euler logarithms at primes

**[Worker 1](URH_WX_NATIVE.md) checked these modules via `URHWXPreleanCheck` at `46b0812e33`.** Import
[`OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeEulerCheck`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeEulerCheck.lean)
for these six modules. The comparison uses coefficients of the
**logarithm** of a standard value. In particular, the coefficient at
$p^2$ includes a factor of $1/2$ in degree one.

### What the arithmetic comparison must supply

An [EulerBranch](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeEuler.lean)
has a standard value $U$ and a coefficient sequence $a$ with
$U(s)=\exp(\sum_n a(n)n^{-s})$ absolutely convergent for $\Re s>1$,
as in [WX03.EulerLog](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Trace.lean).
It is analytic on the strip and at $1+it$ for all sufficiently large $t$.
The latter condition lets a finite list share one regular boundary point.
The identity principle only uses that point and the strip.

For one Hecke value remove the allowed finite Euler factors. Multiply the
resulting standard value by an auxiliary branch, taking `EulerBranch.unit`
when the multiplier is absent. Call the product $U$. Let $V$ be a finite
product of standard values with actual Grand labels. A strip zero of each
factor must imply that label's mark at the same point. `GrandEulerList.ofAdapter`
can obtain this from a centered completion identity. Write $a,b$ for the
two sums of logarithmic coefficients.

For $d\ge 1$, [PrimeMatch](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckePrimeTail.lean)
requires the following three properties.

1. $a-b$ is supported on prime powers.
2. At every sufficiently large prime $p$, the two sequences agree at
   $p^m$ for $1\le m<d$.
3. At **all** primes the differences at $p^m$ for $m\ge d$ have a
   common absolute bound $C$.

For $\sigma=\Re s>1/d$, the low exceptional powers contribute a finite
sum. For the other terms, writing $m=d+j$ gives

$$
|(a-b)(p^{d+j})|\,p^{-(d+j)\sigma}
\le C p^{-d\sigma}(2^{-\sigma})^j.
$$

Both sums on the right converge. `PrimeMatch.analytic` therefore gives a
holomorphic difference series $R(s)$ on that half-plane. The bound is
sharp for these coefficient hypotheses alone. In
[PrimeScope.sharp](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckePrimeScope.lean)
the difference is 1 on $p^d$ and zero elsewhere. The absolute series at
$1/d$ is the divergent sum of reciprocal primes.

`EulerBranch.compare` continues $U=V\exp R$ through the common boundary
point to $1/d<\Re s<1$. A Hecke zero forces $U=0$ and hence $V=0$ there,
even if the auxiliary factor vanishes too. `EulerLift.transfer` returns
one vanishing Grand factor at that very point.

### How to cover the full strip

[URHWXHeckeEulerCases](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeEulerCases.lean)
allows either choice for each object.

* **Increasing cutoffs.** For arbitrarily large $d$ give an `EulerLift`.
  The lists and exceptional primes can change with $d$. For a given
  zero choose $d>1/\Re s$. `selected_cofinal_euler_cover` needs no
  reflection when this works for all objects.
* **Primes and squares.** `PrimeMatch.of_primes_squares` takes $d=3$.
  For each zero with $\Re s\le1/3$, require a Hecke zero at
  $1-\overline{s}$, possibly on a different object. Its real part is at
  least $2/3$, so the second comparison terminates there. The Grand
  adapter reflects the mark back to $s$. An arbitrary witness with only
  the reflected real part would lose the required ordinate.

### The translated character sector

[URHWXHeckeEulerTwist](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeEulerTwist.lean)
uses [WX03.Label](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Labels.lean)
at the original modulus. For $L(s+it,\chi)$ its logarithmic coefficients are

$$
a(p^m)=\frac{1}{m}\left(\frac{\chi(p)}{p^{it}}\right)^m.
$$

`LinearEuler` requires this power law in terms of $a(p)$, support on
prime powers and absolute bound 1 at positive indices. If both sides
have these properties, equality at all sufficiently large primes gives
the comparison for every $d$. `PrimitiveEulerImages` still needs a
selected Grand datum, a branch with these coefficients at good primes
and a one-way mark implication for every primitive character and shift.
The conductor reduction handles the other moduli.
`selected_residual_euler_cover` needs the additional Euler comparisons
only for objects satisfying `OutsideTwists`.

At shift zero, `CharacterPlaces.diagonal` uses separate **Hecke** labels
to supply [WX02.Tower.Diagonal](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindCyclotomic.lean).
`selected_euler_dedekind_cover` also requires `ResidualBoxes`.
`selected_euler_root` keeps the last five readout inputs explicit.
`selected_euler_orders` uses the WX-03 individual-label record, a Grand
image with its bounds and the WX-05 signed-order cases. None of these
applications constructs the selected arithmetic data.

## Number-field place tests

**[Worker 1](URH_WX_NATIVE.md) checked these place tests at `46b0812e33`.** Import
[`URHWXHeckePlaceCheck`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckePlaceCheck.lean)
for all six modules. The [joint pre-Lean entry point](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXPreleanCheck.lean)
includes the previous Euler comparisons through this import.
The direct endpoint `selected_place_cover G h`
takes one `PlaceImage` per selected Hecke object. The field, the
parameters, the labelled Grand list and the completion are fixed before
a zero is given.

### From prime ideals to an Euler branch

A [`PlaceStandard K`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckePlaceSamples.lean)
supplies a value $V$ holomorphic away from one possible pole on $\Re s=1$.
At finite places of $K$ take $|a_v|\le 1$, setting $a_v=0$ on a finite
deletion set. For real $r>2$ accumulating at $2$, require

$$
V(r)=\prod_v (1-a_v(Nv)^{-r})^{-1}.
$$

The formal input uses `HasProd` with [`WX02.twistedFactor`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindEuler.lean).
`PlaceStandard.dedekind D Q` implements this for any supplied Dedekind
continuation $D$ times the correction for $Q$. An identification with
the selected Hecke value, allowing `OmitsFactors`, is still needed.

[`PlaceLog.coeff`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckePlaces.lean)
groups the logarithm by rational index,

$$
b(n)=\sum_v\sum_{\substack{k\ge 1\\(Nv)^k=n}}\frac{a_v^k}{k},
\qquad |b(n)|\le [K:\mathbb Q].
$$

For a fixed $n$, each contributing place has only one possible exponent.
All contributing prime ideals lie above the same rational prime. The
ramification and inertia degree formula bounds their number, including
at ramified primes. Distinct places of equal norm remain distinct summands.

[`PlaceLog.hasProd_outside`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckePlaceSeries.lean)
uses the same count before cancellation to dominate the sum of absolute
values by $[K:\mathbb Q]\sum_{n\ge 2} n^{-\Re s}$. Regrouping by place
and exponentiating gives the Euler product for $\Re s>1$. The identity
principle then extends the sample comparison to that half-plane.
For an existing `EulerBranch`, `LocalTraces.ofSamples` recovers the
positive coefficients and requires `B.coeff 0 = 0` separately.

### The two traces at a good rational prime

[`coeff_prime` and `coeff_square`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckePlaceTraces.lean)
give the two quantities to compare,

$$
T_1(p)=b(p)=\sum_{Nv=p}a_v,\qquad
T_2(p)=2b(p^2)=\sum_{Nv=p}a_v^2+2\sum_{Nv=p^2}a_v.
$$

For example, two norm-$p$ places with parameters $1,-1$ contribute
$0$ to $T_1$ and $2$ to $T_2$. A single norm-$p^2$ place with parameter
$-1$ contributes $0$ and $-2$. Neither the square of the first trace
nor the norm-$p$ places alone determine the second trace.

[`PlaceTest.lift`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckePlaceLift.lean)
adds the auxiliary traces to the source traces and sums the target
traces over the labelled list. Use `LocalTraces.unit` for an absent
auxiliary factor. The constructors `standard`, `linear` and `ofSamples`
allow different fields and degrees across the list. Equality of both
totals outside a finite set gives `PrimeMatch` at $d=3$. The individual
bounds supply the higher-power bound even at the exceptional primes.
`PlaceTest.transfer` therefore reaches each zero with $\Re s>1/3$.

### Recovering the original point on the left third

`AxisPhase` asks for a fixed multiplier $A$ such that $J=AV$ is analytic
on the strip, $A$ is nonzero for $2/3\le\Re s<1$, and $J$ is real at
critical-line points accumulating inside the strip. A constant phase
can be absorbed into $A$. The reflected function
$s\mapsto\overline{J(1-\bar s)}$ is analytic and agrees there with $J$.
Thus a zero of $V$ at $\Re s\le1/3$ gives a zero at $1-\bar s$, where
the multiplier can be cancelled. The finite omissions preserve both
zeros. The Grand adapter returns the witness to $s$ with the same ordinate.

`selected_residual_place_cover` retains the primitive translate test and
allows either cofinal Euler comparisons or the place test for objects
with zeros outside those marks. `selected_place_orders` retains the
separate WX-02, WX-03, Grand and motivic inputs of `selected_euler_orders`.
The selected standards, good-prime identities, reality samples and
Grand mark implications remain open.

## Full strip from finite local degree

**[Worker 1](URH_WX_NATIVE.md) checked these degree tests at `46b0812e33`.** [`URHWXHeckeNewtonCheck`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeNewtonCheck.lean)
imports the six new modules and the earlier place tests.
`selected_newton_cover` takes a `NewtonImage` for each selected Hecke
value. It returns a Grand mark at the original zero throughout the strip.
The proof uses neither `AxisPhase` nor a Grand reflection adapter.

### Which traces to compare

For a fixed source, auxiliary factor and labelled target list, let
$a,b$ be the two aggregate logarithmic coefficient sequences. Set
$t_m=m\,a(p^m)$ and $u_m=m\,b(p^m)$ for $m\ge1$, with $t_0=u_0=0$.
Let $d,e$ bound the respective local degrees at all sufficiently large
rational primes. Count the auxiliary degree in $d$ and sum the degrees
of the target factors in $e$. At each good prime check

$$
t_m=u_m\qquad (1\le m\le D),\qquad D=\max(d,e).
$$

The number of powers per prime is finite. The test still ranges over
all sufficiently large primes. The local degree bounds are mathematical
inputs and cannot be inferred from these samples alone.

[`Newton.Denominator`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeNewton.lean)
represents the reciprocal Euler factor $P$ as a formal power series
with $P_0=1$, $P_n=0$ for $n>d$, and $P T=-X P'$ for
$T=\sum_{m\ge1}t_m X^m$. Define $U$ likewise from $u_m$. Comparing coefficients gives

$$
nP_n=-\sum_{j=1}^n P_{n-j}t_j.
$$

The first $D$ traces therefore determine both denominators. They agree
through $D$ by induction and vanish above $D$. Cancelling the common
denominator gives $T=U$, since its constant coefficient is one.
[`Newton.sharp`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeNewtonFactor.lean)
shows why the final trace matters. For $D>0$, $1-X^D$ and $1+X^D$
agree through trace $D-1$ and give $D$ and $-D$ at trace $D$.

### Obtaining the degrees

* For a [number-field standard](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeNewtonPlaces.lean),
  write $f_v$ for the residue degree of $v$ over $p$. At exponent $m>0$,
  `PlaceLog.primeTrace` sums $f_v a_v^{m/f_v}$ over $v\mid p$ with
  $f_v\mid m$. Each term comes from $1-a_v X^{f_v}$. The bound
  $\sum_{v\mid p} f_v\le [K:\mathbb Q]$ follows from the ramification
  formula. Zero parameters handle omitted places.
* [`DegreeBound`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeDegree.lean)
  also accepts degree-one branches, finite products and existing branches
  recognized by local product samples near $2$. A list of $e$ parameters
  with power sums $u_m=\sum_i z_i^m$ for all $m>0$ gives degree at most $e$.
  Zero entries allow the actual degree to drop at a prime.

### Constructing the selected witness

[`NewtonImage.of_traces`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeNewtonLift.lean)
uses the initial comparison and `LocalTraces` for support and uniform
bounds, including at the bad primes. `NewtonImage.of_places` specializes
to a `PlaceStandard` and a labelled product with `LocalParameters`.
The latter supplies a full power-sum description with parameter norms
at most one. Only the comparison between the two systems stops at $D$.

`PrimeMatch.extend` keeps the same exceptional-prime estimate at every
cutoff $k\ge D+1$. `NewtonImage.cofinal` keeps the same factors and Grand
labels. For a strip zero $s$ choose $k$ so that $1/k<\Re s$ and apply the
existing Euler transfer directly at $s$.

For example, `PlaceTest.split_two` takes a field of degree at most two,
a zero auxiliary coefficient sequence and at most two linear targets.
The existing two-trace test suffices. `PlaceTest.transfer_two` handles
any pair of total degrees at most two.

`selected_residual_newton_cover` accepts a separate primitive-translate
cover and requires the new test only outside those marks.
`selected_newton_orders` still takes Grand reflection for the later
readout, plus the WX-02, WX-03, Grand image and motivic inputs. The
selected arithmetic realizations and trace identities remain open.

## Grid tests for WX-01

**Worker 1 checked the conditional proofs for [BX-15, §34.1](https://github.com/randogelist/attack-on-stokes/blob/01c6b4e17731683d53d29dd08f742e92b56d219c/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L5210-L5267).**
Fix $G$ and a selected Hecke object $L$. For each $k\ge3$, choose
a finite set $A$ of selected Grand data **before** choosing the mesh.
On the [WX-02 rectangles](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindBoxes.lean)
$[1/k,1-1/k]\times[-k,k]$, divide both intervals into $n$ equal
parts. For arbitrarily large $n$ require, simultaneously at all vertices $z$,

$$
\sqrt n\,|F.\mathrm{hecke.value}(L,z)|\le 1
\quad\Longrightarrow\quad
\exists g\in A,\quad \log(n+2)\,|(G.\mathrm{data}\ g).F(z-1/2)|\le 1.
$$

[URHWXHeckeGrid](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeGrid.lean)
gives `selected_grid_iff_cover` and `selected_eventual_grid_iff_cover`.
For sufficiently large $n$, the sentinel 1 in (34.2) exceeds the target
cutoff, so the existential handles even an empty list. A recurring
candidate vanishes at the original zero. `GrandValues.ofAdapter` uses
both mark implications and cancels the shift to recover the same point.
`selected_grid_dedekind_cover` composes with `WX02.GridMatches`.
`selected_grid_providers` and `selected_grid_root` feed these two covers
to the image and readout routes, respectively.

**Which choices can be shared?**
[URHWXHeckeGridScope](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeGridScope.lean)
shows that a list fixed across every box works exactly when it covers
every strip zero of $L$. `GammaLift.singleton_test` gives such a singleton.
For $f(s)=e^{s-1/2}-1$ and $W_j(z)=z-2\pi i j$ in centered coordinates,
the target at $s=1/2+2\pi i j$ must be $j$. Every box admits a finite
list, while the full strip needs infinitely many labels. This is an
abstract example. Allowing a different list on every refinement instead
admits [false positives](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindGridScope.lean).

**Approximate values.**
[URHWXHeckeGridApprox](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeGridApprox.lean)
uses `GridSamples` with eventual absolute error at most $C/n$ at all
vertices. The constant and starting index may depend on the object and
box. Exact values take $C=0$. For either weight $r=\sqrt n$ or
$r=\log(n+2)$, eventually $r|x-y|\le1/2$ for reading $x$ and exact
value $y$. Thus

$$
r|2y|\le1 \quad\Longrightarrow\quad r|x|\le1
\quad\Longrightarrow\quad r|y/2|\le1.
$$

In the forward direction apply the exact test to half the source and
twice the targets. In the converse swap the scalings. They preserve
all zeros. Finiteness lets the error bounds hold together for the entire
list. `selected_approx_iff_cover` works with any `GrandValues` whose
centered functions identify exactly the Grand marks on the strip.

**One Hecke table for both comparisons.**
[URHWXHeckeGridJoint](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeGridJoint.lean)
gives `selected_joint_iff`. For any finite requests of literal Dedekind
and Hecke objects, choose a finite Hecke list containing the requested
Hecke objects and a finite Grand list. On the same arbitrarily fine
meshes test every requested Dedekind object against the Hecke list and
**every** member of that list against the Grand list. Singleton requests
recover the two covers separately. Conversely, pass to eventual tests
and combine finitely many lists. `JointGrids.direct` first composes the
exact covers because the target cutoff need not trigger the next source test.

The import target
[`OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeGridCheck`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeGridCheck.lean)
includes all five grid modules. `selected_joint_of_finite` derives the
joint tests from the BX-16 lifts and their extra product tests.
`selected_joint_image` uses the same adapter for Grand reflection.
`selected_joint_orders` instead uses WX-04 completions and the WX-05
signed orders. Both still require the finite Hecke products and the
Grand image bounds. The selected Grand realization and the unbounded
grid comparisons remain open. No finite computation checks all boxes.

## Finite coefficient tests for WX-01 and WX-02

**Pre-Lean source for [BX-16, §35](https://github.com/randogelist/attack-on-stokes/blob/6e0f87d96d5f6ff36fbdad0942490c03128d2d21/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L5289-L5342).**
[URHWXHeckeSamples](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeSamples.lean)
compares two fixed coefficient sequences $a,b$. Write $f=a-b$, assume
absolute convergence of the difference series somewhere and put

$$
x_N=3+2N,\qquad D_N=\sum_{n=1}^N \frac{f(n)}{n^{x_N}}.
$$

`FiniteSample.passes_iff` and `FiniteSample.liminf_iff` give the proposed
equivalences

$$
\begin{aligned}
(\forall n\ge1,\ a(n)=b(n))
&\iff \|D_N\|\le (N+1)^{-x_N}\quad\text{for arbitrarily large }N\\
&\iff \liminf_{N\to\infty}\|D_N\|^{1/x_N}=0 .
\end{aligned}
$$

If $k$ is the first positive index with $f(k)\ne0$, multiply by $k^{x_N}$.
The term at $k$ eventually equals $f(k)$ and each later term tends to
zero. Choose an integer $p>0$ to the right of a convergence point.
Once $x_N\ge p$, the rescaled terms for $n\ge k$ are bounded by the
summable sequence $\|f(n)\|(k/n)^p$. Earlier terms vanish.
[Dominated convergence for series](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Analysis/Normed/Group/Tannery.lean#L40-L45)
gives $k^{x_N}D_N\to f(k)$ and hence $\|D_N\|^{1/x_N}\to1/k$.
The bound would force the roots to be at most $1/(N+1)$ along unbounded indices.
If all positive coefficients agree, every finite sum vanishes.

`FiniteSample.passes_of_error` accepts estimates $y_N$ when both
$\|y_N-D_N\|\le e_N$ and $\|y_N\|+e_N\le(N+1)^{-x_N}$ hold at the
same arbitrarily large positive indices. A bounded list of successes
cannot certify equality. A first difference beyond that list is invisible.

**WX-01.** Take $a$ from the chosen Grand gamma expansion and $b$ from the
standard Dirichlet series of $V_L$. `finite_iff_odd` converts the test to
and from `OddMatch`. The expansion converges somewhere and the standard
series converges on $\Re s>1$, so a common convergence point exists.
`finite_lift_iff` preserves the original function and centered datum.
[URHWXHeckeShared](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeShared.lean)
offers two ways to supply `h1`. Both require the finite tests and
the other lift data. The local version needs the chosen entire functions
and their one-way strip readout. The shared version uses `G` and a
single `SampledLifts` choice `S` for all $L$.

**WX-02 from the same standards.** For each represented field $K$ take a
fixed nonempty list $L_1,\dots,L_m$ of general Hecke objects. Compare
the ideal-counting coefficients $c_K(n)$ to the Dirichlet convolution
$b_{L_1}*\cdots*b_{L_m}$ by the same finite test. `product_test_iff`
relates that test in both directions to

$$
D_K(s)=\prod_{i=1}^{m} V_{L_i}(s)\qquad(0<\Re s<1),
$$

where $D_K$ is the supplied Dedekind continuation. The nonzero residue
provides a convergence point for the ideal series. Multiply the standard
series on $\Re s>1$ by [Dirichlet convolution](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/LSeries/Convolution.lean#L142-L149).
Analytic uniqueness on the plane with $1$ and the finitely many possible
boundary poles removed identifies the product on the strip. Conversely,
continue the identity back to the right and use coefficient uniqueness.

At a zero of $D_K$, some $V_{L_i}$ vanishes. Multiplication by its omitted
Euler factors gives a marked zero of $L_i$ at that very point. The extra
hypothesis `h : S.Products` supplies these field lists and their tests.
It is independent of the finite-Hecke product `h3`.

| Application | Result |
|---|---|
| `WX01.selected_finite_cover G S` | `h1` using only the individual tests |
| `S.hecke_of_products h` | `h2` from the extra convolution tests |
| `WX01.selected_finite_dedekind_cover G S h` | The same-point composite by `ZeroCover.trans` |
| `WX01.selected_finite_providers G S h h3` | The image route's `DownwardProviders` |
| `WX01.selected_finite_root G S h h3 h4 h5 h6 h7` | The conditional readout root |

## Twisted characters and the remaining points

[URHWXHeckeTwist](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeTwist.lean)
constructs a separate strip family of $T=(N,\chi,t)$ with $N>0$, any
Dirichlet character modulo $N$ and $t\in\mathbb R$. Write $v=s+it$ and
$d=(q,\psi)$ for its primitive character at $q=\operatorname{cond}\chi$.
For the [project completion](../langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean#L21-L53)
the proposed `DirichletTwist.zero_iff` reads

$$
L(v,\chi)=0\quad\Longleftrightarrow\quad
C_{d,t}(s)=0,\qquad
C_{d,t}(s)=
\begin{cases}
  \xi(v) & \psi=1,\\
  q^{v/2}\,\widehat L(v,\psi) & \psi\ne1 .
\end{cases}
$$

The omitted Euler factors are nonzero since $\Re v=\Re s>0$.
The [forward implication](../langlands-assembly/LanglandsAssembly/AHVRPNTStandardCompletionBridge.lean#L129-L157)
uses the primitive completion bridge. In reverse, a primitive principal
character forces $q=1$. The pole-clearing factor $v(v-1)/2$ is nonzero
on the strip. For the other characters the conductor power is nonzero.
The completed function is entire and nonzero at $s=2-it$. Analytic
uniqueness then supplies the nonvanishing point required by `StripLFamily`.

`conductor_cover` and `primitive_cover` give both directions on strip
marks. Thus `twist_cover_iff` reduces coverage of this whole sector to
coverage of the translated primitive completions. For a finite product
with possible Euler omissions, `product_zero` selects a vanishing factor
at the given point. The factor may vary with the zero.

For $s$ in the strip, `twisted_mark_iff` identifies exactly when it is a
translated primitive mark. A primitive zero $w$ with $\Re w=\Re s$
gives $t=\Im w-\Im s$, hence $s+it=w$. The Grand datum must realize
the **translated** completion at $s$. A Grand mark at $w$ alone is
insufficient. Once those images are supplied, `selected_cover_iff_outside`
leaves precisely the selected zeros whose real part occurs for no
primitive Dirichlet zero. This uses no line law.

## Matching logarithmic derivatives

[URHWXHeckeLog](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeLog.lean)
also works for general strip families. For one $L$, let $V$ agree with its
value on the strip. Choose finitely many actual Grand data $g_i$ and
entire functions $W_i$ with $W_i(s)=0$ implying the mark of $g_i$ at
$s$ on the strip. A shared adapter supplies these functions via
`GrandLogSum.ofAdapter` with $W_i(s)=(G.\mathrm{data}\,g_i).F(s-1/2)$.

On a common connected domain containing the strip, require $V$ and $B$
meromorphic, with $B$ holomorphic throughout the strip. At distinct points
accumulating at a point of the domain, require the complex identity

$$
\frac{V'}{V}=B+\sum_i c_i\frac{W_i'}{W_i},\qquad c_i\in\mathbb C.
$$

`LogLift.onStrip` allows an interior accumulation point and $V=F.\mathrm{hecke.value}(L)$
using only the given strip holomorphy. Samples escaping to infinity alone
do not qualify here. The earlier odd-sample route uses Dirichlet series
uniqueness for that case.

`meromorphic_match` propagates the identity to punctured neighborhoods.
The strip is connected and $V$ is nonzero somewhere there, so a zero
of $V$ has finite positive order. Its logarithmic derivative has
[order $-1$](../LeanCutout/NativeMathlib/MMSMFoundation/Mathlib/Analysis/Meromorphic/Order.lean#L992-L1007).
If every $W_i(s)$ were nonzero, the right side would be holomorphic at
$s$. Thus `LogLift.transfer` gives a Grand witness at the same $s$.
This argument permits signed weights and arbitrary nonzero constant
rescalings.

For the mixed endpoint `selected_log_cover prim other`, two inputs remain.

1. `prim` supplies the comparisons for each $C_{d,t}$ with samples
   accumulating at $3$ and a meromorphic correction on the plane.
2. `other` supplies a `LogLift` only for a selected $L$ having at least
   one zero outside the translated primitive marks. `product_not_outside`
   excludes every represented finite product from this obligation.

The selected family still needs both comparisons. With the
[WX-02 Euler realization](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekind.lean#L117-L152)
`h`, the proposed composition after importing both modules is

```lean
WX01.selected_log_dedekind_cover prim other (WX02.selected_h2 h)
```

`selected_log_providers` fills the coverage record for the image route.
`selected_log_root` supplies `h1` and leaves `h2` through `h7` explicit.

## Why the obligation stays open

[`StripLFamily`](../The_end_of_rh/TheEndOfRH/Core/Family.lean#L41-L51)
gives no field, character or conductor. The [Grand data](../langlands-assembly/LanglandsAssembly/LanglandsCompletion.lean#L11-L17)
supply no relation between the two families. In
[`URHWXHeckeScope.lean`](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeScope.lean),
`other_six` and `no_cover` test the abstract signature. Add $s-1/2$ to the
literal trivial Hecke sector. Keep the trivial finite product. Let Grand
mark only $1/2+i$ and the motivic object mark only $1/2$. Centered unit
atoms on the axis give zero gaps in both sectors. The other six readout
inputs hold, but the extra Hecke zero at $1/2$ has no Grand witness.
This example does not identify the intended selected objects.

**Earlier evidence.** [Worker 1](https://github.com/randogelist/test/actions/runs/50551457973/job/155981348397)
built `URHWXHeckeScope` and its import `URHWXHecke` at
[`02631ab4e3`](https://github.com/randogelist/attack-on-stokes/commit/02631ab4e3ab5d0080fbb299b4105eded507e218).
Of the [14 axiom reports](URH_WX_NATIVE.md), nine list only `propext`,
`Classical.choice` and `Quot.sound`. The five `selected_*` declarations
also use `RHAX00_FAMILY_DATA`. The realization arguments remain required.

**Continuation.** [Worker 1](https://github.com/randogelist/test/actions/runs/50553066027/job/155986332930)
built `URHWXHeckeLog` and its import `URHWXHeckeTwist` at
[`0c3db3382b`](https://github.com/randogelist/attack-on-stokes/commit/0c3db3382b411858fd8fd58506ba946e9115120c).
Of the 24 reports, 19 list the three standard axioms. The five selected
applications also use `RHAX00_FAMILY_DATA`. The Grand comparisons for
primitive twists and the remaining selected objects are still inputs.

**BX-16.** The target
`OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeShared` imports
`URHWXHeckeSamples` and builds on the original conditional Hecke route.
[Worker 1](https://github.com/randogelist/test/actions/runs/50554578784/job/155991068104) built both modules at `ea608b24f7`. The selected
Grand data, the arithmetic descriptions of the Hecke objects and the
unbounded sample estimates remain to be supplied.
