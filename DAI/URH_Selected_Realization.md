# One selected realization for the URH chain

**20 December 2026 · B-Tier · [main snapshot 9f8d633527](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/The_end_of_rh/UniversalRH/AxiomaticContext.lean#L11-L22)**

**Finding.** A single pole list attached to each selected Grand completion can play two roles. It gives the deterministic subtraction for WX-I06 and identifies which approximating Hecke row is the ideal-count row for WX-I02. The same completion transfers Hecke zeros for WX-I01 and reflects Grand zeros for WX-I04. The input identifying the selected arithmetic objects, the class fits and the one-sided estimate remain open.

[Worker 3](https://github.com/randogelist/test/actions/runs/50572568457/job/156047706666) finished the [requested build](https://github.com/randogelist/test/blob/40c15396b28f9d7c4d5c1ed501778dc2ae66b46b/requests/dai-urh-selected-realization-ee044b53d7-e03.json) on attempt 1 with exit 0 at `ee044b53d7`. The [spine](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L128) and [selected_realization](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/main.lean#L21) give two covers, reflection, a Grand image, ideal counts and the URH conclusion from the displayed inputs. Of 17 axiom reports, [Polar.mellin](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L199) and [Polar.line](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L222) use only Lean’s three standard axioms. The other 15 additionally use `RHAX00_FAMILY_DATA`. No printed list contains `sorryAx`. This is a native build of the conditional implications. The [pass index](URH_WX_LEAN_PASS_INDEX.json) records it as W18.

## 1. The four obligations on the same objects

Fix a [Completed](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandCompleted.lean#L26-L37) record for every actual `selectedFamilies.grand.Datum` $g$. Write $V_g$ for its entire function and $Z_g$ for the selected predicate. Require the exact mark correspondence, the functional equation on that same object and the absolutely convergent Euler logarithm

$$
Z_g(s)\iff V_g(s)=0,\qquad
V_g(1-\bar s)=\varepsilon_g\overline{V_g(s)},\qquad
V_g(s)=Q_g(s)\exp\left(\sum_{n\ge2} c_g(n)n^{-s}\right)\quad(\Re s>1).
$$

Here $|\varepsilon_g|=1$, $Q_g$ has no zeros on $\Re s>1$ and the $c_g(n)$ are supported on prime powers. Choose the [pole list](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06PoleList.lean#L15-L24) $\mathcal B_g$ independently of any zero exclusion. Repeated entries count multiplicities. Every $\beta\in\mathcal B_g$ has $\Re\beta\le1$. Require the germ at $3$

$$
Q_g(s)=U_g(s)P_g(s),\qquad
P_g(s)=\prod_{\beta\in\mathcal B_g}(s-\beta),
$$

where $U_g$ is holomorphic and nowhere zero throughout $\Re s>1/2$. This extra hypothesis is `Polar`. An arbitrary `Completed` need not provide it. In particular one cannot hide unknown zeros inside a purported unit.

| Contract | How W18 uses the shared data | Independent evidence needed |
|---|---|---|
| I01 | `hecke` uses a single $g(L)$ per selected Hecke label $L$ | A genuine standard row, finite omissions and the right product comparison |
| I02 | `Lift.counts_iff_pole` reads the pole at $1$ in the list for $g(L)$ | A fixed approximating row for every represented field and the pole there, or direct ideal counts |
| I04 | `reflection` applies [Completed.completion](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandCompleted.lean#L110-L117) and the functional equation | The completed function and its exact selected marks |
| I06 | `Polar.mellin` constructs the sampled identity. `Polar.line` uses the one-sided test | Control of actual centered prime coefficients. The registered image route also needs the model and transfer |

**Earlier recognition on the registered route.** The proof in [main](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/main.lean#L32) constructs the image first. On paper, [Encoding.strip](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L469) already supplies `NoOne`. A mark at $s=1$ would force $1<1$. Thus [fields_iff_ideal](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L432) followed by [dedekind_exact](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L336) yields I02 from the shared lifts, poles, field fits and encoding before any prime estimate. The direct route can derive the same exclusion from the Grand line law.

## 2. A pole in the prime subtraction identifies the field row

For each selected $L$, fix a [row](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassModel.lean#L19-L25) with standard function $W_L$, coefficients $a_L$ and a finite Euler omission relation to the selected value. Fix $g=g(L)$, an entire multiplier $R_L$ nonzero for $\Re s>0$ and an entire clearing factor $B_L$. Require on $\Re s>1$

$$
R_L Q_g=B_L,\qquad \operatorname{finitePart}_g=W_L .
$$

These are stronger than pointwise zero coverage. They compare arithmetic functions in their convergence half-plane. The chosen label and row must be independent of the tested zero and of the approximation cutoff.

**I01.** The product identity gives $R_L V_g=B_LW_L$. The row is holomorphic on the complement of a single possible pole on $\Re s=1$. The identity theorem on that connected complement carries the equality into the open strip. [Omission recovery](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHecke.lean) sends a selected Hecke zero to $W_L(s)=0$. Since $R_L(s)\ne0$, one obtains $V_g(s)=0$ and hence $Z_g(s)$. No division by $B_L(s)$ is needed.

**I02.** Near $3$ the same comparison gives $B_L=R_LU_gP_g$. Both sides are holomorphic on the connected half-plane $\Re s>1/2$, so the equality holds at $1$. As both multipliers are nonzero there,

$$
B_L(1)=0\iff 1\in\mathcal B_g. \tag{1}
$$

This equivalence itself needs no zero exclusion. It uses the uncentered $s$ coordinate. The corresponding centered coordinate is $1/2$.

Now assume [NoOne](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassPoint.lean), which follows from I06 alone via `GrandImage.no_right`, or from the direct disk argument below. Then $R_L(1)V_g(1)\ne0$. Let $K$ have a literal Dedekind continuation. Assume [Approx](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassApprox.lean#L43-L60) for the fixed $a_L$ over $K$. This asks for arbitrarily large $N$ and a class character $\chi_N$ with

$$
\sum_{n=1}^{N}\frac{|a_L(n)-a_{\chi_N}(n)|}{n^2}\le\frac{1}{N+1}.
$$

The [boundary theorem](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassBoundary.lean#L123-L130) gives `Pass K a_L` iff $B_L(1)=0$. Combining `approx_iff` with (1) proves the new comparison

$$
\boxed{\quad
\big(\forall n\ge1,\ a_L(n)=\#\{\mathfrak a\subseteq\mathcal O_K:N\mathfrak a=n\}\big)
\iff 1\in\mathcal B_{g(L)} .
\quad} \tag{2}
$$

The hypotheses on the row, the pole factor, approximation and nonvanishing at $1$ are essential to this deduction. A pole alone cannot identify $K$. The arithmetic content of the existential version `fields_iff_ideal` is exactly the existence of a selected ideal-count row per represented field under these hypotheses. Apply [selected_class_h2](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXDedekindClassCheck.lean) to obtain the Dedekind-to-Hecke cover. With the ideal counts supplied independently, `dedekind_exact` obtains I02 without any use of I06.

## 3. Derive the Mellin identity before estimating cancellation

Fix one $g$ and suppress its subscript. For $n\ge2$ set

$$
v_n=(\log n)c(n),\qquad b_n=\sum_{\beta\in\mathcal B}n^{\beta-1},
\qquad E(N)=\sum_{2\le n\le N}(v_n-b_n).
$$

At $n=1$ both rows are zero. This uses exactly the delta correction in `PoleList.poleRow`. Thus $E(0)=E(1)=0$. The subtraction is prescribed by the same pole list used in (2). There is no choice of centering after looking at the deficits.

For every $\eta>0$, absolute convergence of the Euler logarithm at $1+\eta/2$ and $\log n\ll_\eta n^{\eta/2}$ imply

$$
\sum_{n\ge2}\frac{|v_n|+|b_n|}{n^{1+\eta}}<\infty . \tag{3}
$$

This is the [logMul convergence lemma](https://github.com/leanprover-community/mathlib4/blob/v4.33.0/Mathlib/NumberTheory/LSeries/Deriv.lean) for $v_n$ and the bound $|b_n|\le|\mathcal B|$ for the pole row. Taking $\eta=1/2$ gives $|E(n)|\ll n^{3/2}$. Consequently the absolute abscissa of $\sum E(n)n^{-s}$ is at most $5/2$.

Write $D_x(s)=\sum_{n\ge1}x_n n^{-s}$. Near $s=3$, Abel summation and [abel_shift](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Shift.lean#L67-L106) give

$$
D_v(s)=\frac{P'(s)}{P(s)}+J(s)+s D_E(s+1)+R(s),
$$

$$
J(s)=\sum_{\beta\in\mathcal B}
\left(\zeta(s+1-\beta)-\frac1{s-\beta}-1\right),\quad
R(s)=\sum_{n\ge1} E(n)
\left[n^{-s}-(n+1)^{-s}-s n^{-s-1}\right].
$$

The [pole series](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06PoleList.lean#L82-L98) identifies $J$ with an entire function by removal. On compact subsets of $\Re s>1/2$, the bracket is $O_K(n^{-\Re s-2})$. The initial bound on $E$ therefore makes $R$ holomorphic throughout this half-plane. Only the identity near $3$ is needed for $D_E$.

Set $\phi(w)=3+5w/(1-w)$ and $F(w)=V(\phi(w))$. Differentiate the completed Euler product near $3$. Its logarithmic derivative is $U'/U+P'/P-D_v$. The two polar terms cancel. This yields exactly the required germ at $w=0$

$$
F'=F\left[A-\phi'\phi D_E(\phi+1)\right],\qquad
A(w)=\phi'(w)\left(U'/U-J-R\right)(\phi(w)). \tag{4}
$$

The correction is holomorphic on the full open disk. Equation (4) is the sampled identity (73.2) in the register, on the actual completion. Its construction uses no square-root error bound. This is the role of `Polar.mellin`.

## 4. The remaining estimate can use fourth powers

Define $x_-=\max(-x,0)$ and

$$
T(N)=\frac1N\sum_{1\le n<N}\Re E(n)
=\sum_{2\le n<N}(1-n/N)\Re(v_n-b_n).
$$

The [Lean input WeightedLower](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Weighted.lean#L11-L13) is

$$
\forall\epsilon>0,\quad\sum_{N\ge2}\frac{T(N)_-}{N^{3/2+\epsilon}}<\infty . \tag{W}
$$

For every completed Euler object as above, (3) gives the following **equivalent paper target** without any pointwise Ramanujan bound

$$
\boxed{\quad\forall\delta>0,\quad
\sum_{m\ge2}\frac{T(m^4)_-}{m^{3+\delta}}<\infty .\quad} \tag{S}
$$

**Proof.** Write $H(N)=NT(N)$ and $D(n)=(H(n+1)-2H(n)+H(n-1))_+$. Then $D(n)=(\Re(v_n-b_n))_+$, so $\sum D(n)n^{-1-\epsilon}<\infty$ by (3). For $a=m^4$, $b=(m+1)^4$, $h=b-a\asymp m^3$, subtract $\sum_{a<t<b}(n-t)_+D(t)$ from $H(n)$. The resulting sequence is concave on $[a,b]$ and lies above its chord. It follows that

$$
H(n)_-\le H(a)_-+H(b)_-+h\sum_{a<t<b}D(t).
$$

Sum against $n^{-5/2-\epsilon}$. The endpoint cost is bounded by a constant times $m^{-3-4\epsilon}(T(a)_-+T(b)_-)$. The curvature cost is bounded by a constant times $\sum_{a<t<b}D(t)t^{-1-\epsilon}$ because $h^2a^{-5/2-\epsilon}\asymp a^{-1-\epsilon}$. This proves (S) implies (W).

Conversely, let $r$ be the integer part of one third of the smaller adjacent gap at $a=m^4$. The intervals $[a-r,a+r]$ are disjoint and $r\asymp m^3$. For $1\le j\le r$, the centered second difference identity gives

$$
2H(a)_-\le H(a-j)_-+H(a+j)_-+r\sum_{|t-a|<r}D(t).
$$

Indeed $H(a+j)+H(a-j)-2H(a)$ is the sum of the second differences at $t$ with weights $(j-|t-a|)_+$. Sum over $j$, multiply by $a^{-5/2-\epsilon}$ and then sum over $m$. The endpoint terms are controlled by (W) using disjointness. The curvature costs are summable by (3) as above. The left side controls $\sum_m T(m^4)_-m^{-3-4\epsilon}$. Every $\delta>0$ occurs. This proves the equivalence.

W18 uses (W) directly. The interpolation argument for (S) is on paper only. It reduces the number of tested cutoffs to order $X^{1/4}$ through $X$. Each sample still uses the full earlier prime-power row. Absolute convergence (3) controls interpolation and does not prove (S).

## 5. From the selected realization to URH

**Direct route, `full_shared_poles`.** Supply the actual completions and lifts, a pole factorization per Grand object, and `FieldRows` as in (2). Prove (W) for every $g$. Equation (4) and $F(0)=V(3)\ne0$ allow [MellinMatch.nonzero_of_minus_abscissa](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06PrefixGerm.lean#L140-L167) to exclude all zeros in the disk. Its inverse map is $(s-3)/(s+2)$, so there is no mark with $\Re s>1/2$, including the point $1$. Reflection from the completed functional equation proves the selected Grand line law. This supplies the missing nonvanishing in (2). No auxiliary model is needed for this implication to the URH conclusion.

**Registered route, `full_shared_residual`.** Supply an actual automorphic model $S$, the package `PrimeCayleyContinuationInputs S` and an encoding $e$ of every selected Grand datum. Require the local equality

$$
S.\mathrm{poleFactor}_{e(g)}(s)\,S.\mathrm{standardL}_{e(g)}(s)=V_g(s)
\quad\text{near }3.
$$

Require also that any right-hand mark of $g$ lies strictly below $\Re s=1$ and has a nonzero model pole factor. These checks are independent of the germ. The upper bound from `Completed` alone only gives $\Re s\le1$. Since the normalized completion divides by $V_g(3)$, the constant $V_g(3)$ gives [UnitMatch](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Unit.lean#L56-L62). Its [diskMatch and energy_iff_line](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06Unit.lean#L81-L119) allow the same test to be required only when the encoded datum fails `RegularRight ∧ AfterRemoval`. On those objects (W) gives the line law via (4), hence the model energy. [GrandImage.of_diskMatch](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXI06Grand.lean#L62-L85) then supplies the registered object on $I=\operatorname{range}(e)$ and the right exclusion for all $g$. This argument transfers the conclusion through the germ. Any claim that the model prime coefficients literally coincide with $v_n$ still requires their identification.

**Full tagged conclusion in both routes.** For the finite-Hecke sector use [WX03.OtherZeros](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Cover.lean#L62-L80) on the remaining labels. For each motive use [WX05.OrderCase](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Orders.lean#L61-L105). Nonzero signed order forces a mark of the corresponding literal Dedekind field. Its line law follows from the Grand law via I01 and I02. Right detection plus motivic reflection therefore excludes every off-line mark, as does direct off-line detection. [selected_iff_other_zeros](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Cover.lean#L108-L114) now gives `UNIVERSAL_RH selectedUniversal`. The historical product version `full_mixed` instead accepts `MixedSupply`. The pointwise route leaves the registered I03 product obligation intact.

## 6. What remains to be realized

[RHAX00_FAMILY_DATA](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/The_end_of_rh/UniversalRH/AxiomaticContext.lean#L11-L22) selects a record. The [record type](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/The_end_of_rh/TheEndOfRH/Providers/Coverage.lean#L8-L18) does not impose the identifications needed here. This limitation has a concrete test. The [Grand type](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/langlands-assembly/LanglandsAssembly/LanglandsCompletion.lean#L11-L16) permits two data with zero statistics and respective single marks $1/4$ and $2/3$. The [Hecke type](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/The_end_of_rh/TheEndOfRH/Core/Family.lean#L37-L49) permits one label with value $s-1/2$. Such carriers fail I01 at $1/2$, reflection on the first Grand datum and I06 on the second. They illustrate the missing constraints in the type. This says nothing adverse about the intended arithmetic families.

The first substantive construction is a selected Hecke label $L_K$ and its selected Grand datum $g(L_K)$ for each represented $K$. For the trivial character the intended local factor is $\prod_{\mathfrak p\mid p}(1-X^{f_{\mathfrak p}})^{-1}$. Multiplying its geometric series counts the choices of prime-ideal exponents with total residue-degree weight equal to the exponent of $p$ in $n$. Unique ideal factorization then gives the ideal counts for all positive $n$. Identifying that Euler product with the fixed selected row would settle that field's I02 comparison directly. Alternatively prove the class fit and exhibit $1$ in the shared list. Separately identify the completed functions and pole units for the entire Grand carrier, including data outside the image of the Hecke lifts.

No classical PNT, StrongPNT, AHVRPNT or Montgomery theorem has been identified that bounds the negative part of this prescribed row for every required datum. A comparison must control its signs, weights, pole subtraction and quantifiers. Neither a full-field realization nor the estimate has been established here.

**Register status.** All seven supplier contracts remain open. See [the B-Tier register](URH_CONDITIONAL_CLOSURE_B-TIER.txt), §§83–87, for the W18 dependencies, a separate proof of the reverse implication from exact ideal rows, a residue criterion and a one-sided window test. The additional paper arguments have no W18 verification.

Remaining WX endpoints: 7
