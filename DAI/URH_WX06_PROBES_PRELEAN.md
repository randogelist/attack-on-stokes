# WX-06 / WX-I06 · From two scalar prime sums to the Grand bound

**PreLean pass 3.** [Register revision 7, §§44 and 52–54](URH_CONDITIONAL_CLOSURE_B-TIER.txt) motivates a sufficient test at every integer cutoff. The [check target](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06ProbeCheck.lean) connects it to both the original WX-06 budget and the selected URH root. [Worker 1](URH_WX_NATIVE.md) checked the conditional implications via `URHWXPreleanCheck` at `46b0812e33`.

The main simplification is to sample the centered error at the integers twice. The first sampling makes the two Abel identities finite. The second gives a shifted L-series of the same error. Its absolute convergence supplies the analytic coefficient of a first-order ODE. Both sampling errors need estimates. Sections 3 and 4 below give these estimates on paper under the register's arithmetic hypotheses.

**[Pass 4 · One even reading and exact pole subtraction](URH_WX06_EVEN_PRELEAN.md).** For the energy conclusion, the new source accepts one even reading at the same sampled identity. It also constructs the correction for finite pole lists under explicit hypotheses and retains the two-reading route for the complex error.

## 1. What to supply

Fix the actual model $S$, index set $I$, continuation package $P$ and selected right-zero maps. For each $d$ in `residualImage S I`, use its actual coefficients $v_n=S.\mathrm{vonMangoldt}(d,n)$. Set

$$
E_N=\sum_{2\le n\le N}v_n-M_N,\qquad M_0=M_1=0.
$$

Use the following two inputs for this **same** $E$.

1. Supply `MellinMatch` at the center of the actual continuation. The constructor `ResidualProbes.of_center` accepts the separated Euler, pole and sampling identities in §4 instead.
2. Prove the two bounds in §2. Alternatively, supply finite combinations of matched primitive-character readings with subpower remainders as in §3 and assume the corresponding sharp reconstruction.

`ResidualProbes.estimate` gives the image energy field. `GrandImage.of_probes` converts it to the prescribed radius bounds. The constructors keep the index set, selected predicates and continuation package fixed. There is no common constant across objects.

| Entry point | Extra input | Result |
| --- | --- | --- |
| `selected_grand_sparse_of_probes` | WX-04 readouts | The exact WX-06 bound at arbitrarily large anchors |
| `selected_urh_of_probes` | Downward providers, Grand reflection, motivic order cases | Selected URH |
| `selected_urh_of_character_probes` | Grand PLSI adapter, Hecke lifts, Dedekind Euler realization, finite Hecke supply, character reconstruction and matches, motivic order cases | Selected URH via `selected_urh_shared_of_order_cases` |

The first result uses the actual sequences $b_G,f_G,a_G$ in the readouts. For every $g$ and every $J$ it gives some $j\ge J$ with $b_G(g,j)(f_G(g,j)-a_G(g,j))\le1$. The last two results use the same Grand image for the Grand and motivic sectors.

## 2. The discrete criterion

Write $a_X=\mathrm{width}(X)$ and $E_0(n)=\Re E_n$, $E_1(n)=\Im E_n$ in this section. For $y\ge6$ use

$$
w_0(y)=16\frac{(y-\sin y)^2}{y^6},\qquad
w_1(y)=32\frac{(y-\sin y)((2+\cos y)y-3\sin y)}{y^7}=-w_0'(y).
$$

Take $k_l(n)=\sqrt n/w_l(\log n)$ on that tail and $k_l(n)=1$ elsewhere. Define

$$
u_l(n)=\frac{E_l(n)-E_l(n-1)}{k_l(n)},\quad
D_l(X)=\sum_{n=1}^X n^{-a_X}u_l(n),\quad
D_\pm(X)=D_0(X)\pm\tfrac12 D_1(X).
$$

The test is $|D_\pm(X)|\le C_\varepsilon(X+1)^\varepsilon$ for each $\varepsilon>0$ and all $X$. Finite exceptions can be absorbed in the constant. On conjugation $D_+$ becomes $D_-$. Conjugate the main term as well as the atoms. A self-conjugate $E$ needs only $D_+$.

The finite Abel identity, with $A_m=\sum_{n\le m}u_l(n)$ and $a=a_X$ held fixed, is

$$
D_l(X)= X^{-a} A_X +
 \sum_{m=1}^{X-1}(m^{-a}-(m+1)^{-a}) A_m\qquad (X\ge1).
$$

The [normalized kernel and moving-width contraction](../langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffAbelKernel.lean) charge at most one third of the running maximum of $|A_m|/(m+1)^\varepsilon$ once $X$ is large. The forcing term uses the hypothesis at $\varepsilon/2$ and $a_X\le\varepsilon/2$. Apply `CONTRACTING_PREFIX_ENVELOPE_BOUNDED`. The reverse implication follows from positivity and total mass one. This is the equivalence in `small_damped_iff_prefix`.

The second identity has no moving parameter,

$$
E_l(X)=k_l(X)A_X-\sum_{m=0}^{X-1}(k_l(m+1)-k_l(m))A_m.
$$

The draft bounds the reciprocal weights and their derivatives by $y^{16}$ for $y\ge6$. This deliberately loose polynomial is absorbed by every positive power of $x$ at $y=\log x$. The mean value theorem and $1/\sqrt{m+1}\le2(\sqrt{m+1}-\sqrt m)$ give total variation including the endpoint of order $O_\varepsilon((X+1)^{1/2+\varepsilon})$. Splitting $\varepsilon$ between the factors yields the same exponent for $E_X$. No quantitative version of (53.3) is needed here.

## 3. Matching the literal statistic

Use the compact tests $f_\pm(t)=(1\pm t/2)(\varphi*\varphi)(t)$, with $\varphi(t)=\max(0,1-|t|)^2$. For the convention $\widehat f(y)=\int f(t)e^{-ity}\,dt$, the even transform is $w_0$ and the odd transform is $i w_0'$. Thus the real part of the odd pairing contributes $w_1\,d\Im E$ with the positive sign. Use the continuous extensions at zero for the Fourier calculation. The discrete low-frequency replacement occurs afterwards.

**Paper estimate for the `CellMatch` input.** Assume (52.1), bounded $M'$ on $[1,\infty)$ and exact integer atoms. At $X\ge2$ write $h_{l,X}(x)=x^{-1/2-a_X}w_l(\log x)$. For $n-1\ge e^6$, the atom at $n$ has exactly the discrete coefficient. Only the continuous subtraction differs. The discrepancy on $(n-1,n]$ is bounded by

$$
\int_{n-1}^{n}|h_{l,X}(x)-h_{l,X}(n)|\,|M'(x)|\,dx
\le C n^{-3/2}.
$$

Indeed $a_X$ stays in $[0,a_2]$ and both $w_l,w_l'$ are bounded on the tail. The finitely many earlier cells have uniformly bounded discrepancies, including the cell crossing $e^6$. Increase $C$ on that finite set. The test support lies in $[-2,2]$, so the correction pairing is bounded by $\|f_\pm\|_\infty$ times the local $L^1$ norm of the cutoff-one fixed response. The normalization is

$$
D_\pm(X)=-\pi\,\mathrm{primeStatistic}(\chi,X,f_\pm)
           +\text{correction pairing}+\text{cell error}.
$$

For a primitive character use $v_n=\chi(n)\Lambda(n)$ and $M_n=\mathbf1_{q=1}(n-1)$ for $n\ge1$. The pole correction starts at $1$. The draft takes the resulting discrepancy inequality as input. `CellMatch.error` uses [MOVING_BASE_RESPONSE_L1_BOUND](../langlands-assembly/LanglandsAssembly/AHVRPNTCompactCorrection.lean) and a convergent $3/2$-series to bound it uniformly. `CellMatch.small` takes reconstruction for the specific character only. `CellMatch.span` builds a one-term match for the finite-combination route.

The general `CharacterSpan` permits signed coefficients, fixed tests, a finite list depending on the datum and a subpower error. An empty list requires the desired bound itself. The explicit `cx : AHVRPNT_UNCONDITIONAL` in the character root acts on primitive characters. The draft never invokes the project's standing declaration `ahvrpntUnconditional`. Extending this route to a Grand datum requires the actual arithmetic comparison.

## 4. The sampled Mellin identity

Write $s=\phi(w)=3+5w/(1-w)$, $F(w)=P.\mathrm{continuation.regularized}(d,w)$ and

$$
L_E(s+1)=\sum_{n\ge1}E_n n^{-s-1},\qquad
D(s)=\sum_{n\ge2}v_n n^{-s}.
$$

The draft uses the following three local identities at $w=0$. The derivatives on the left are with respect to $w$. The terms $A,R,B$ below are pulled back by $\phi$.

$$
\frac{F'}{F}=\frac{(Q\circ\phi)'}{Q\circ\phi}-\phi'D,\qquad
\frac{(Q\circ\phi)'}{Q\circ\phi}=\phi'(B+A),\qquad
D=B+\phi\,(L_E(\phi+1)+R).
$$

`EulerCenter` uses the actual logarithmic derivative of the original product and `centerGerm` transports it to $F$. `SampleCorrection` requires $A,R$ holomorphic throughout the disk and the same $B$ in the last two identities. The polar part cancels before continuation.

**Paper construction of $R$ under §44.** Assume (44.1)–(44.3), the absolute moment and bounded $M'$. For $n\ge1$, let $E(x)$ be the real-argument summatory error and form

$$
R(s)=\sum_{n\ge1}\int_n^{n+1}
 \left[(E(x)-E_n)x^{-s-1}+E_n(x^{-s-1}-n^{-s-1})\right]\,dx .
$$

Away from the measure-zero right endpoint the first difference is bounded by $\sup|M'|$. The moment gives $|E_n|\ll n^{5/4}$. On a compact subset of $\Re s>1/2$ put $\sigma=\min\Re s$. The first term costs $O(n^{-1-\sigma})$ and the second costs $O(n^{-3/4-\sigma})$ by differentiating $x^{-s-1}$. These bounds are summable. The integrals are entire in $s$ on each finite cell. Normal convergence gives a holomorphic $R$ using only the initial moment. Near $3$, (44.3) now gives the last identity. In particular this correction requires no prior square-root error bound.

**Continuation in the draft.** The two readings give $|E_n|\ll_\varepsilon n^{1/2+\varepsilon}$ for $n\ge1$. Mathlib's L-series convergence theorem puts the absolute abscissa at most $3/2$. Therefore $L_E(\phi+1)$ is analytic on the open unit disk. The three identities yield the local ODE

$$
F'=F\left[\phi'(A-\phi R)-\phi'\phi\,L_E(\phi+1)\right].
$$

The identity theorem extends the ODE to the disk. Since $F(0)\ne0$, [analyticODE_zeroFree](../langlands-assembly/LanglandsAssembly/GrandRHTaylorObstruction.lean) applies. The [disk-energy equivalence](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX06DiskEnergy.lean) recovers the original finite prime–Laguerre energy field including the continued values at removed poles.

## 5. Evidence boundary

The Lean sources encode the discrete bounds, variation, L-series argument, conditional transfer and assembly. They take the scalar matches and center identities as hypotheses. The continuous Fourier calculation, the cell estimate and the construction of $R$ above are paper arguments. A zero-free disk cannot be assumed in order to manufacture the correction. Choosing an arbitrary $M$ that makes $E$ vanish merely moves the problem into the center identity.

[Source order and check inventory](URH_WX06_PRELEAN_PREFIX.txt) · [Original task](URH_WX_TASKS/WX-06_Grand_Sparse_Bound.txt) · [Earlier finite polynomial criteria](URH_WX06_PRELEAN.md)
