# WX-01 / WX-I01 · Hecke zeros at the same Grand point

**WX-01 remains open for the selected family.** The original conditional
cover has a native receipt. The twist and logarithmic derivative extensions
are pre-Lean source.
The [task](URH_WX_TASKS/WX-01_Hecke_to_Grand.txt) and
[revision 4, §31](https://github.com/randogelist/attack-on-stokes/blob/7a248894a0f8f9510a6cdbe0f7adc6efd41dff05/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4759-L4769)
require the same type. Write `F` for
[`TheEndOfRH.RHAxioms.selectedFamilies`](../The_end_of_rh/UniversalRH/AxiomaticContext.lean#L11-L17).

```lean
ZeroCover F.hecke.marked (grandMarked F.grand)
```

The [original endpoints](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHecke.lean)
and [new comparisons](#matching-logarithmic-derivatives) share the namespace
`Secondgen.Admission.OddURH.WX01`. Each row gives a sufficient construction
of this argument.

| Declaration | What still has to be supplied for every selected Hecke object |
|---|---|
| `selected_local_cover realize` | A selected Grand datum and a `LocalCompletion` with the one-way mark identification below. Only the chosen objects need completions. |
| `selected_hecke_cover G liftL` | A `GlobalPLSIAdapter` for the selected Grand predicate and a `GammaLift` into some `G.data g`. Odd samples suffice for the series comparison. |
| `degree_one_cover E C realize` with `H := F.hecke` and `F := F.grand` | A degree-one arithmetic realization with the stated Euler factors, `ExactAutomorphicCoverage` and forward `HistoricalFamilyCoverage` into the selected Grand family. |
| `log_cover` at the selected families | A finite Grand logarithmic derivative comparison for each selected Hecke object. |
| `selected_log_cover prim other` | Comparisons for [translated primitive characters](#twisted-characters-and-the-remaining-points) and for the selected objects with zeros outside those marks. |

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

## Twisted characters and the remaining points

**Pre-Lean source.** [URHWXHeckeTwist](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeTwist.lean)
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

**Pre-Lean source.** [URHWXHeckeLog](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeLog.lean)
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
