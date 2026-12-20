# WX-05 / WX-I05 · Motivic readouts from prime powers and a strip test for reflection

**[Worker 1](URH_WX_NATIVE.md) checked the first ten modules at `a776f38708`. The [compact recovery extension](URH_WX05_PRELEAN_PREFIX.txt) passed at `46b0812e33`. [Worker 2](URH_WX_NATIVE.md) checked the growth and right-half-plane extensions at `32785d4522`. Both selected-family obligations remain open.**

For a fixed selected object, the construction below derives both readings, the divisor and the gap from a right-half-plane realization. It uses two evaluations of a finite approximation to the logarithmic derivative, one on each side of the critical line. Their difference detects the zeros on the line with their actual orders. A separate disk calculation recovers the full reading, including every off-line zero.

Section 6 applies this to Artin $L$-functions, including direct sums of monomial representations. The missing step is to identify **every selected $m$** with an appropriate arithmetic object or give a separate construction for it.

The [WX-05 guide](URH_WX_TASKS/WX-05_Motivic_Readouts.txt) specifies the [retained readout contract](https://github.com/randogelist/attack-on-stokes/blob/7a248894a0f8f9510a6cdbe0f7adc6efd41dff05/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L910-L928). Revision 4 uses the weaker [WX-I05 reflection contract](https://github.com/randogelist/attack-on-stokes/blob/7a248894a0f8f9510a6cdbe0f7adc6efd41dff05/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4811-L4822). Section 1 gives an exact finite-sample criterion for that contract. Section 8 checks an example in which the construction succeeds and the WX-07 inequality fails.

## 1. What can be proved before arithmetic realization?

Let $F$ denote `TheEndOfRH.RHAxioms.selectedFamilies`. Fix $m$ in `F.motivic.Object` and put

$$
V(s)=F.\mathrm{motivic}.\mathrm{value}(m,s),\qquad
Z(s)\ \Longleftrightarrow\ 0<\Re s<1\ \land\ V(s)=0.
$$

Write $s=1/2+x+iy$. The [strip fields](../The_end_of_rh/TheEndOfRH/Core/Family.lean#L41-L51) already give a **canonical counting measure**

$$
\mu_m=\sum_{Z(s)} \operatorname{ord}_s V\,\delta_{(x,y)} .
$$

Indeed $V$ is holomorphic on a connected open strip and nonzero somewhere. Its zeros are isolated with positive finite orders. Exhaust the strip by compact rectangles strictly inside it to obtain countability. Distinct marks have distinct centered coordinates, so the mass of each singleton is exactly its order. The measure is concentrated on marks. Local finiteness at the strip boundary still needs justification.

Two exact tests apply to this measure.

* The `atom` field holds **iff** `ReflectLeft Z` holds. For a right mark use itself. For a left mark use the reflected abscissa and the ordinate of the witness. Conversely a positive singleton must come from a mark, and its abscissa forces the stated reflection. In fact [every AxisReadout implies this reflection](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXResidual.lean#L19-L30) since a positive singleton cannot belong to the exceptional null set of `support`.
* At $B_0=5/2$ the `integrable` field holds **iff**
  $\sum_{Z(s),\,x\ne0}\operatorname{ord}_s V/(1+y^2)<\infty$.
  Indeed $2<u=B_0-x<3$ and
  $1/3\le u(1+y^2)/(u^2+y^2)\le3$. On $x=0$ the axis kernel vanishes. The [odd-anchor comparison](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXFirst.lean#L25-L54) then gives integrability for every $j$.

The two tests are independent. The [single left zero](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXResidual.lean#L150-L175) of $s-1/4$ passes the sum test and rules out **every** readout. Even the dual relation $V(s)=-V^\vee(1-s)$ with $V^\vee(s)=s-3/4$ leaves that obstruction intact. In the other direction, $\sin(\pi/s)\sin(\pi/(1-s))$ has same-ordinate reflection, but the marks $1/n,1-1/n$ for $n\ge3$ make the sum diverge. They also accumulate at finite boundary points, precluding a nonzero entire completion with those marks.

These are tests of the signature. [RHAX00 and the selected override](../The_end_of_rh/UniversalRH/AxiomaticContext.lean#L11-L20) leave the motivic field arbitrary. Interpreting that field as the single-left-zero family keeps the other fields and the Dedekind override intact. Thus the signature alone cannot entail H-05. This says nothing adverse about any particular intended motive.

### An exact test for the active reflection requirement

The argument `M` of [selected_urh_of_images](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXImage.lean#L121-L134) asks only for `ReflectLeft` at each $m$. Here is an equivalent criterion using finite samples of **the given $V$ alone**. It needs no continuation, dual, divisor or prime model.

For an integer $k\ge5$ let $I_k=[1/k,1/2-1/k]$. For $n\ge1$ sample $x$ at the $n+1$ equally spaced points of $I_k$, endpoints included. Use integer $r$ in both minima

$$
L_{k,n}(x)=\min_{|r|\le kn}|V(x+ir/n)|,\qquad
R_{N,n}(x)=\min_{|r|\le Nn}|V(1-x+ir/n)|.
$$

**Finite comparison.** For every $k\ge5$ there exist positive integers $N,d,C$ such that at arbitrarily large $n$, at every sampled $x$,

$$
R_{N,n}(x)^d\le C\big(L_{k,n}(x)+1/n\big). \tag{1}
$$

The reflected height $N$ is fixed **before** the mesh is refined. All three integers may vary with $k$ and $m$. The comparison is equivalent to `ReflectLeft Z`. Requiring it at every $n\ge1$ gives the same criterion.

**Proof.** Write $l_k,r_N$ for the continuous minima obtained by allowing all heights in $[-k,k]$ and $[-N,N]$ respectively. Holomorphy gives bounded first derivatives on the two compact rectangles. Thus the minima are Lipschitz in $x$ and replacing either by its sampled minimum costs at most a constant times $1/n$, uniformly in $x$.

Assume reflection. The left rectangle contains only finitely many zeros. Choose $N$ large enough to retain a reflected witness for each. Near each distinct left zero abscissa $\alpha$ we have

$$
l_k(x)\asymp |x-\alpha|^{a_\alpha},\qquad
r_N(x)\asymp |x-\alpha|^{b_\alpha},
$$

where $a_\alpha,b_\alpha$ are the **largest** orders at the respective abscissae in the two rectangles. For the upper estimate, use the height of a zero of maximal order. For the lower estimate, factor at each zero into a power and a unit bounded away from zero. The distance to the zero is at least $|x-\alpha|$ and the remaining compact part of a sufficiently narrow band is zero-free. This also covers zeros on the edges.

Choose $d\ge1$ with $d b_\alpha\ge a_\alpha$ for every $\alpha$. This is the sharp local exponent condition for $r_N^d\le C l_k$. Away from these neighborhoods $l_k$ has a positive minimum, which also handles the empty case. On the bounded range of the minima the $d$th power is Lipschitz. Increasing $C$ absorbs the mesh error and gives (1) at every $n$.

Conversely, enclose any left mark in one such rectangle and approach its abscissa $\alpha$ by sampled points along the successful meshes. The left minima tend to zero. Equation (1) and continuity give $r_N(\alpha)=0$. Compactness attains that minimum at a height in $[-N,N]$. The resulting mark belongs to the same $m$ and has real part $1-\alpha$. This proves reflection.

For example, $(s-1/4)^2(s-3/4-i)$ passes with $N=1,d=2,C=10$. Indeed $L_{k,n}(x)\ge |x-1/4|^2/4$ by horizontal distances. Using height $1$ in the right grid gives $R_{1,n}(x)\le(25/16)|x-1/4|$, so $R_{1,n}^2\le(625/64)L_{k,n}$. It has no same-ordinate reflection. Taking $d=1$ loses the comparison near $1/4$ once that point is interior to $I_k$. Thus (1) permits the change of ordinate and multiplicity allowed by the active contract. Establishing (1) for the actual selected values remains an input.

## 2. A sufficient realization for one selected object

The following inputs are sufficient. All constants, coefficients and identifications may depend on $m$. No zero-line law, zero sum, first integral, resolvent decomposition or statistic limit enters the inputs.

1. **Arithmetic continuation.** Give log Euler coefficients $c(q)$ at prime powers $q\ge2$ including the bad local factors. Require absolute convergence of $\sum_q c(q)q^{-s}$ for $\Re s>1$ and a meromorphic continuation $L$ to $\Re s>0$ of
   $L(s)=\exp(\sum_q c(q)q^{-s})$.
   For a local factor $\prod_\ell(1-\alpha_{p,\ell}p^{-s})^{-1}$ the coefficient at $p^k$ is $\sum_\ell\alpha_{p,\ell}^k/k$ in its log expansion. On the open strip require $L=uV$ with $u$ holomorphic and nowhere zero. Equality of values is the case $u=1$.
2. **Boundary orders.** On $\Re s=1$ give the finite list of all zeros and poles of $L$, with signed orders $d_\beta$ (positive at zeros, negative at poles). Prove regularity and nonvanishing elsewhere on this line. The list may be empty. This condition is separate from absolute convergence on the open right half-plane.
3. **Completion and reflection.** Give $Q>0$, finitely many shifts $\Re\mu_\ell\ge0$, and $|\omega|=1$. Put
   $G(s)=Q^{s/2}\prod_\ell\Gamma_{\mathbb R}(s+\mu_\ell)$,
   $\Gamma_{\mathbb R}(v)=\pi^{-v/2}\Gamma(v/2)$ and $\Lambda=GL$.
   Require $\Lambda(s)=\omega\overline{\Lambda(1-\bar s)}$ on a set with a limit point inside the strip. Both sides are holomorphic there, so the identity holds on the strip.
4. **Growth in one band.** For some finite $C,D>0$ and all sufficiently large $|t|$ require
   $\log^+|\Lambda(\sigma+it)|\le C(1+|t|)^D$ uniformly in $1/2\le\sigma\le2$. Here $\log^+ r=\log\max(1,r)$.

A dual functional equation suffices for input 3 if the dual also continues meromorphically to $\Re s>0$ and its coefficients and gamma shifts are the complex conjugates of the original ones, with the same $Q$ and matching normalization. On $\Re s>1$ these data give $\Lambda^\vee(s)=\overline{\Lambda(\bar s)}$. Meromorphic uniqueness propagates this identity to $\Re s>0$. Substitution in $\Lambda(s)=\omega\Lambda^\vee(1-s)$ returns to **this $m$** at $1-\bar s$, preserving the ordinate. No identification of the object labels is required.

**Claim.** These four inputs give an `AxisReadout` for $Z$ at every $B_j=5/2+2j$ with the measure in §1. The full reading is given in §4 and the independent arithmetic reading in §5. Taking this construction pointwise gives exactly the argument `h5` in [selected_b_tier_root](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHBTier.lean#L52-L62) whenever the inputs cover the entire selected family.

## 3. Complete the function and fix the divisor

Put $\beta^*=1-\bar\beta$ and define

$$
C_0(s)=\prod_\beta\big((s-\beta)(s-\beta^*)\big)^{-d_\beta},
\qquad J(s)=C_0(s)\Lambda(s)\quad(\Re s>0).
$$

Reflection interchanges the two linear factors with two minus signs, giving $\overline{C_0(1-\bar s)}=C_0(s)$. On the right half-plane $G$ is holomorphic and zero-free by [the gamma integral and zero/pole description](https://dlmf.nist.gov/5.2#i). At each $\beta$ the two orders $-d_\beta,d_\beta$ cancel exactly and the continued product has a nonzero value. In particular a simple pole at $1$ yields $s(s-1)$, with no residual zero. For $\Re s>1$ the exponential Euler representation is nonzero. On the strip $C_0Gu$ is a holomorphic unit.

Extend $J$ to $\Re s<1$ by $\omega\overline{J(1-\bar s)}$. The definitions agree on the overlap by input 3. This gives an entire $J$ with no zeros on $\Re s\le0$ or $\Re s\ge1$. In particular the left boundary has already been corrected. Any trivial zeros needed to cancel gamma poles in a continuation of $L=J/(C_0G)$ contribute no additional completed zeros. Define

$$
H(z)=J(1/2+z),\qquad H(z)=\omega\overline{H(-\bar z)} .
$$

Then $H(z)=0$ iff $Z(1/2+z)$, with identical orders. Reflection sends $x+iy$ to $-x+iy$ with the same order. Take `CenteredDivisor.F` to be $H$, its multiplicity to be the order of $H$ (zero at a regular nonzero point), and its divisor to be $\mu_m$. The two zero maps, singleton identity, positivity equivalence, null complement and reflected-zero field of [CenteredDivisor](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHDivisor.lean#L14-L26) all follow. Every compact set now meets only finitely many atoms.

### Polynomial form of the boundary data

The [right-half-plane construction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Standard.lean) starts after pole clearing. Write $U=PL$ and use a second polynomial $Z_1$ to record the remaining zeros of $U$ on $\Re s=1$. Both polynomials have roots only on that line. At each point of the line require equality of the analytic orders of $U$ and $Z_1$, including order zero. This also handles extra factors in $P$ provided their orders occur in $Z_1$.

Write $P^*(s)=\overline{P(1-\bar s)}$ and likewise for $Z_1$. The [paired correction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Pairing.lean) is

$$
\frac{P P^*}{Z_1 Z_1^*},\qquad
J_+=P^*G\,\frac{U}{Z_1 Z_1^*}.
$$

With monic polynomials this differs from the earlier convention by a constant sign. The [filled quotient](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Removal.lean) uses the punctured limit. For example, if $U$ and $Z_1$ have simple zeros at $\beta$, its value is $U'(\beta)/(Z_1'(\beta) Z_1^*(\beta))$. Ordinary pointwise division would lose this nonzero value. The new strip unit follows from the one for $U$. Applying the equation twice at a nonzero strip value forces $|\omega|=1$. The [gluing argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Glue.lean) now constructs the completion on the entire plane.

## 4. The full reading and the first integral

For real $B>1/2$ write $W_B(x,y)=(B-x)/((B-x)^2+y^2)$. At $B=B_j$ put $S_j=B_j+1/2=3+2j$ and define

$$
f_M(m,j)=\Re\frac{H'(B_j)}{H(B_j)}
=\Re\left(\frac{C_0'}{C_0}(S_j)+\frac{G'}G(S_j)
-\sum_q c(q)(\log q)q^{-S_j}\right).
$$

The series of derivatives converges locally uniformly here since $\log q=O(q^{1/2})$ and the log Euler series converges absolutely for $\Re s>1$. We prove the identity

$$
\Re\frac{H'(B)}{H(B)}=\int W_B\,d\mu_m . \tag{2}
$$

The reflection symmetry below explains why the real constant in this identity is zero.

### Growth needed for the disk calculation

We first show $\log^+\max_{|z|=R}|H(z)|=O_m(R\log(2R))$ for $R\ge2$.

* On $\Re s\ge2$ the Euler series is uniformly absolutely bounded and $C_0$ has at most polynomial growth. The gamma integral bounds $|\Gamma(v)|$ by $\Gamma(\Re v)$ for $\Re v>0$. For $1\le t\le C_m(1+R)$ the [gamma recurrence](https://dlmf.nist.gov/5.5#E1) reduces $\Gamma(t)$ to a bounded value on $[1,2]$ times at most $O_m(1+R)$ factors of size $O_m(1+R)$. This gives the claimed log bound there. On $\Re s=2$ the gamma bound is constant, so $J$ has at most polynomial growth on that line. Reflection treats $\Re s\le-1$.
* For $|\Re z|\le3/2$, input 4, the polynomial bound on $C_0$ for large heights, and reflection give $\log^+|H(z)|\le A(1+|\Im z|)^D$ after enlarging constants. Removable points lie in a bounded part where $H$ is continuous. Divide by $(z+2)^p$ with $p$ large enough to get a function bounded by $M$ on the two vertical edges. Choose an integer $h$ with $2h>D$. For $\delta>0$ multiply the quotient by $\exp(\delta(-1)^{h+1} z^{2h})$. The real part of $(-1)^{h+1} z^{2h}$ is bounded above by a constant $K$ on the band and is asymptotic to $-|\Im z|^{2h}$ uniformly at either end. The product tends to zero on the horizontal edges of expanding rectangles. The maximum principle bounds it by $M e^{\delta K}$ throughout. Letting $\delta$ decrease to zero proves polynomial growth in the band.

The PreLean argument uses an alternative estimate for the [shifted gamma factors](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Gamma.lean). With $x=\Re(s+\mu)/2\ge1$ and $n=\lceil x\rceil$, the integral and recurrence give
$\left|\Gamma_{\mathbb R}(s+\mu)\right|\le\Gamma(x)\le\Gamma(x+1)\le n!\le n^n$.
The middle comparison uses monotonicity on $[2,\infty)$. For $\Re s\ge2$ the [exterior estimate](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Exterior.lean) is

$$
 |J(s)|\le \exp\big(M+k\Re s\log|s+2|\big),\qquad M=\sum_q |c(q)|q^{-2},
$$

where $k$ is a nonnegative integer large enough for the conductor, the gamma factors and the rational correction. The [band argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Phragmen.lean) divides by $((s+2)(3-s))^{2k}$. The modulus of the base is invariant under reflection and at least one on the closed band. The quotient is bounded by $e^M$ on both edges. At high ordinates the [rational correction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05BandFactors.lean) preserves finite log growth. For $T=|\Im s|$, any $CT^d$ is eventually at most $\exp(\pi T/6)$, and $\pi/6$ is below the strip threshold $\pi/3$. Phragmén–Lindelöf therefore bounds the quotient by $e^M$ throughout. Combining the three regions yields the [circle estimate](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05OuterCircle.lean) with exponent $M+2kR\log(2R)$ for $R\ge4$.

### Disk proof of (2)

Use a radius $R>2B$ with neither $R$ nor $2R$ the modulus of a zero. List zeros $\rho=x+iy$ with repetitions. Remove the interior zeros by dividing $H$ by the finite product of

$$
b_\rho(z)=\frac{R(z-\rho)}{R^2-\bar\rho z},\qquad |\rho|<R .
$$

These factors have modulus one on the circle. The log modulus $v_R$ of the resulting zero-free function is harmonic up to the boundary, with boundary values $u_R(\theta)=\log|H(Re^{i\theta})|$. This is the disk argument behind the [Poisson–Jensen formula, Theorem 42.2](https://davidaltizio.web.illinois.edu/math542-notes.pdf#page=113).

Write $H(z)=a z^e+O(z^{e+1})$ at zero, $a\ne0$. Taking the mean at the origin gives

$$
\langle u_R\rangle=v_R(0)=\log|a|+e\log R+
   \sum_{0<|\rho|<R}\log(R/|\rho|).
$$

Here $\langle\cdot\rangle$ denotes normalized angular average. This lower bound and the growth estimate give $\langle|u_R|\rangle=2\langle u_R^+\rangle-\langle u_R\rangle=O_m(R\log(2R))$ for large $R$. At radius $2R$ each nonzero root inside $R$ contributes at least $\log2$. Hence the number $n(R)$ of interior zeros, including the $e$ central copies, is $O_m(R\log(2R))$.

The symmetry of $u_R$ gives $\langle u_R\cos\theta\rangle=0$. In the Poisson formula on the real radius

$$
v_R(B)=\langle u_R\rangle+
2\sum_{\ell\ge1}(B/R)^\ell\langle u_R\cos(\ell\theta)\rangle ,
$$

the linear term therefore vanishes. Differentiating the absolutely locally convergent series and summing from $\ell=2$ gives $|v_R'(B)|\le C B\langle|u_R|\rangle/R^2$ for $B/R<1/2$. Here the derivative is along the real axis.

The logarithmic derivatives of the removed factors now give

$$
\Re\frac{H'(B)}{H(B)}
=v_R'(B)+\sum_{|\rho|<R}
 \left(W_B(x,y)+\Re\frac{\bar\rho}{R^2-B\bar\rho}\right).
$$

The real parts of $\bar\rho/R^2$ sum to zero by reflection with multiplicity inside the same disk. After subtracting them the absolute error per root is bounded by

$$
\frac{B|\rho|^2}{R^2|R^2-B\bar\rho|}\le \frac{2B}{R^2}.
$$

Thus the discrepancy from the finite $W_B$ sum is $O_m(B\log(2R)/R)$. Take increasing admissible radii to infinity. Every summand is positive since $x<1/2<B$. Monotone convergence gives (2) and finiteness together. The central zero, if present, contributes $e/B$.

On this divisor `axisKernel B` equals $W_B$ off the axis and zero on it. Its integral at $B_0$ is bounded by the finite full reading. The restriction to the axis also has finite $B/(B^2+y^2)$ integral. The same proof works at every anchor.

### A second disk proof using an upper bound on a sequence of circles

The [PreLean disk estimate](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05DiskEstimate.lean) only needs a sequence of radii $16r\to\infty$ with $|J(z)|\le e^M$ on $|z-1/2|=16r$, where $M\ge0$ and $M/r^2\to0$. Work in the original coordinate. Fix $a=1/2+B$ and $b=1/2-B$. Take $r>|b-a|$. Divide $J$ by the polynomial

$$
P_r(z)=\prod_{|w-1/2|\le4r,\ J(w)=0}(z-w)^{\operatorname{ord}_w J}.
$$

At each removed point fill in the [analytic quotient](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Factor.lean). The resulting entire function $g$ has no zero on the closed disk of radius $4r$. The completed equation extends from the open strip by analytic uniqueness. Reflection permutes the factors of $P_r$ with their orders, so $g'/g$ has opposite real parts at $a$ and $b$. At $a$ its real part is exactly the discrepancy between the full reading and the finite sum in (2).

On the outer circle each removed root is at distance at least $12r$ from $z$ and at most $5r$ from $a$. Thus $|P_r(a)|\le|P_r(z)|$. By the [maximum modulus principle applied to the entire quotient](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Outer.lean), for $|u|<3r$ we have

$$
\left|\frac{g(a+u)}{g(a)}\right|\le\frac{e^M}{|J(a)|}\le e^L,\qquad
L=M+1+\big|\log|J(a)|\big|.
$$

Take the [primitive](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05LogDisk.lean) $F(0)=0$ of $g'(a+u)/g(a+u)$ on this disk. Its exponential is the normalized quotient, so $\Re F\le L$. Borel–Carathéodory gives $|F|\le4L$ on $|u|\le2r$. Cauchy's estimate on circles of radius $r$ gives $|F'|\le4L/r$ on $|u|<r$. Apply Schwarz's lemma to $F'-F'(0)$ there to get

$$
\left|\Re\frac{g'(a)}{g(a)}\right|
\le |F'(b-a)-F'(0)|\le \frac{8L|b-a|}{r^2}\longrightarrow0.
$$

The proof includes roots exactly on either circle. It requires no zero count. The same sequence works for each fixed anchor. Positivity gives the unrestricted sum, and [every growing radius](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Formula.lean) gives the same limit.

**Why control growth.** The [quadratic unit](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Twist.lean) $e^{(s-1/2)^2}$ preserves the strip match, all orders and the reflection equation. Multiplying $J$ by it adds $2B$ to the full reading while leaving the disk sums unchanged. If (2) holds for the original completion it fails for this new one.

## 5. Arithmetic recovery of the critical trace

Only inputs 1 and 2 are needed to recover the critical part of $\mu_m$. The construction uses the log Euler coefficients through $X$ and the pole polynomial

$$
P(s)=\prod_{d_\beta<0}(s-\beta)^{-d_\beta}.
$$

Then $U=PL$ is holomorphic on $\Re s>0$ and has the same zeros and orders as $V$ in the strip. The finite statistic takes no strip values or zeros as input.

### A finite approximation from the Euler coefficients

Use the disk coordinates $w(s)=(s-3)/(s+3)$ and $s(w)=3(1+w)/(1-w)$. For natural $X\ge3$ take $d=\max(1,\lfloor\sqrt{\log X}\rfloor)$. Let $T_X$ be the Taylor polynomial through degree $d$ at $w=0$ of

$$
P(s(w))\exp\left(\sum_{q\le X}c(q)q^{-s(w)}\right).
$$

Put $U_X(s)=T_X(w(s))$. This uses finite series arithmetic. In particular $q^{-s(w)}=q^{-3}\exp(-6\log(q)\,(w+\dots+w^d))$ modulo $w^{d+1}$. In derivative quotients below use the derivative in $s$, so $U_X'=T_X'(w(s))\,6/(s+3)^2$.

For each compact subset $K$ of the right half-plane, some $0<\theta_K<1$ satisfies

$$
\sup_K \big(|U_X-U|+|U_X'-U'|\big)=O_K(\theta_K^d). \tag{3}
$$

To see this, on $|w|\le1/5$ one has $\Re s(w)\ge2$. The omitted log series has norm at most $X^{-1/2}\sum_q|c(q)|q^{-3/2}$. The finite and infinite exponents are uniformly bounded there. The error after exponentiation and multiplication by $P$ is still $O(X^{-1/2})$. Cauchy's estimate bounds the difference of the coefficients at degree $\ell$ by $O(5^\ell X^{-1/2})$. Summing through $d$ even on the unit disk costs $O(5^d X^{-1/2})$, which decays faster than any geometric sequence in $d$ since $\log X\ge d^2$ for large $X$.

For the exact holomorphic function $U(s(w))$ take $\max_K|w(s)|<r<r'<1$. Its Taylor tail on $|w|\le r$ is $O((r/r')^d)$ by the Cauchy bound on $r'$. Applying the derivative estimate on the smaller compact image of $K$ and using the chain rule proves (3). The Euler expansion is used only near $s=3$.

### A prime-power version of the reflection test

Under inputs 1 and 2, the comparison (1) stays equivalent to `ReflectLeft Z` if both grids at mesh $n$ are evaluated on **the finite function** $U_{2^{n^2}}$. This version needs neither the functional equation nor the growth estimate.

Indeed $U=PL$ has the same marks as $V$, so §1 applies to $U$. Fix $k,N,d,C$ in (1), with $d$ here denoting the comparison exponent. At cutoff $2^{n^2}$ the Taylor degree is $\lfloor n\sqrt{\log 2}\rfloor$ for $n\ge2$. On the two fixed rectangles (3) gives error $o(1/n)$, uniformly in the grid points. Taking a minimum of absolute values changes it by at most this error. The fixed power is Lipschitz on the common bounded range. Thus one may pass in either direction between (1) for $U$ and for the finite functions by increasing $C$ and discarding finitely many meshes. Even evaluation errors bounded by $1/n$ can be absorbed this way. The condition still requires arbitrarily fine successful grids for every $k$.

### One statistic for all compact tests

For a real continuous compactly supported test $\phi$ let $\eta=1/(4d)$, $h=1/d^2$, $t_k=kh$, $s_\pm(t)=1/2\pm\eta+it$. Set $D_X=U_X'/U_X$, using zero wherever the finite denominator vanishes. Define the finite sum

$$
\mathcal P_m(X,\phi)=\frac{h}{2\pi}
\sum_{|k|\le d^3}\phi(t_k)
  \Re\left(D_X(s_+(t_k))-D_X(s_-(t_k))\right). \tag{4}
$$

For $X<3$ use zero. The same rule works for every $j,N$. It is linear in the test and generally nonlinear in the Euler data. We claim

$$
\lim_{X\to\infty}\mathcal P_m(X,\phi)
=\sum_{Z(1/2+iy)}\operatorname{ord}_{1/2+iy} V\,\phi(y). \tag{5}
$$

**Local comparison.** Enlarge the support interval slightly at both ends, avoiding zeros at the endpoints on the axis. In a sufficiently narrow closed rectangle around this segment the only zeros of $U$ are the finitely many axis zeros $s_l=1/2+iy_l$ of orders $e_l$. Indeed the zeros are isolated in a larger compact rectangle. For large $d$ the two sampling lines over the support lie in this rectangle. Factor $U(s)=g(s)\prod_l(s-s_l)^{e_l}$ with $g$ a holomorphic unit there. On the two lines $|U|\ge c\eta^E$ with $E=\sum_l e_l$. Estimate (3) then gives $|U_X|\ge c\eta^E/2$ and

$$
D_X(s_\pm)=\frac{U'}U(s_\pm)+O(\theta^d\eta^{-2E}).
$$

This uniform error tends to zero faster than any power of $1/d$. Its weighted sum tends to zero since $h$ times the number of grid points in the support stays bounded. Thus the finite zero-denominator convention cannot change (5).

**Normalization and limit.** The difference of $g'/g$ on the two lines is $O(\eta)$. Each simple pole term of the logarithmic derivative contributes exactly

$$
\frac1{2\pi}\Re\left(\frac1{\eta+i(t-y_l)}
-\frac1{-\eta+i(t-y_l)}\right)
=\frac{\eta}{\pi(\eta^2+(t-y_l)^2)}=p_\eta(t-y_l).
$$

Multiply by $e_l$ for the actual order. Each kernel has integral one and total variation $2/(\pi\eta)$. For a compactly supported Lipschitz $\phi$ the error of the grid sum against $p_\eta(t-y_l)$ is at most

$$
h\left(\operatorname{Lip}(\phi)+2\|\phi\|_\infty/(\pi\eta)\right).
$$

Indeed each interval costs at most its length times the variation of the product there. Integrating the absolute derivative of the product gives the displayed bound. The grid covers the support once $d$ is large. The integral tends to $\phi(y_l)$, with error $O_\phi(\eta\log(2/\eta))$ by integrating $\operatorname{Lip}(\phi)|t-y_l|$ within distance one and bounding the tails by $2\|\phi\|_\infty$. Since $h/\eta\to0$, this proves (5) with error $O_{m,\phi}(\log(2d)/d)$ for fixed Lipschitz tests. For continuous tests use uniform piecewise linear approximation on a common compact interval. The sampled kernel masses are bounded by $1+2h/(\pi\eta)$ by the same variation estimate applied to the kernel itself.

**The limit used in PreLean.** The [sampled kernel argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Kernel.lean) also gives the qualitative limit directly for continuous tests. Put $u=(t-y)/\eta$ and let $v$ be the left endpoint of the cell containing $u$. Its width is $h/\eta=4/d$. Give that cell the value $\phi(y+\eta v)/(1+v^2)$ if the corresponding index is sampled, and zero otherwise. The integral divided by $\pi$ is exactly the finite kernel sum. Each fixed $u$ eventually lies in a sampled cell and $v\to u$. Since $0\le u-v\le4$, we have $1+u^2\le33(1+v^2)$. Dominated convergence now gives $\phi(y)$, even for a pole between grid points.

The [local slope comparison](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Slope.lean) works at one limiting point $z$ of order $n$ at a time. Divide both parts of the difference quotient for $D_X-U'/U$ by $(s-z)^{2n}$. The denominator tends to the square of the local unit, while (3) and $|s-z|\ge\eta$ force the numerator to zero. The regular parts of the two slopes then cancel in the limit. Allowing the sampled ordinate to vary toward $\Im z$ gives a neighborhood estimate, so compactness gives a uniform error after subtracting the finite pole sum on a fixed window.

### Odd tests and order of limits

For the project's [odd tests](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCompactTest.lean#L19-L60) use

$$
\phi_{j,N}(t)=\min(1,\max(0,N+1-|t|))\,\frac{B_j}{B_j^2+t^2}.
$$

Define the arithmetic reading directly from (4) by

$$
a_M(m,j)=\lim_{N\to\infty}\lim_{X\to\infty}\mathcal P_m(X,\phi_{j,N}). \tag{6}
$$

For fixed $j,N$, (5) is precisely integration of $\phi_{j,N}$ against the second-coordinate pushforward of $\mu_m$ restricted to $x=0$. This is the [critical trace convention](../langlands-assembly/LanglandsAssembly/PLSIAHVRPNTExhaustion.lean#L11-L24). The tests increase to $B_j/(B_j^2+t^2)$. Section 4 gives finite mass against this weight, so monotone convergence identifies (6) with the critical resolvent. The error constants in (5) may depend on the nearby off-axis zeros and their distances. No uniformity in $m,j,N$, effective cutoff or exchange of the two limits is claimed.

## 6. An arithmetic class with explicit coefficients

**Artin case.** Let $\rho$ be a complex representation on $E$ of a finite Galois group $\mathcal G=\operatorname{Gal}(K/\mathbb Q)$. For the strip values of $L(s,\rho)$ the readout exists whenever this Artin function is holomorphic throughout the open strip. This includes direct sums of representations induced from one-dimensional characters. A selected object gets this construction as soon as its $V$ agrees with the Artin function up to a strip unit. For reflection alone, equality of the marks with the positive-order zeros suffices even in the meromorphic case.

### Local factors and the boundary

At each $p$ use the inertia group $I_p$ and Frobenius $F_p$ on the invariant space. The inputs for (4) are the logarithmic coefficients from the [Artin determinant, Prasad and Yogananda, §2.1](https://www.math.iitb.ac.in/~dprasad/artin.pdf#page=2) and the pole polynomial

$$
c_\rho(p^k)=\frac{\operatorname{tr}(F_p^k\mid E^{I_p})}{k},\qquad
P_\rho(s)=(s-1)^b,\quad b=\dim E^{\mathcal G}.
$$

In this formula $F_p$ denotes the induced linear operator, including at a ramified prime. Its eigenvalues are roots of unity, so $|c_\rho(p^k)|\le\dim(E)/k$ and the log series converges absolutely for $\Re s>1$. We justify the polynomial $P_\rho$ next.

By [Brauer induction, Artin formalism and reciprocity](https://www.math.iitb.ac.in/~dprasad/artin.pdf#page=4), write the character as $\sum_i n_i\,\mathrm{Ind}_{H_i}^{\mathcal G}\chi_i$ for one-dimensional $\chi_i$ and integers $n_i$. Then $L(s,\rho)=\prod_i L_i(s)^{n_i}$ meromorphically, where the $L_i$ are the finite-order Hecke functions over $K^{H_i}$ with their own conductors. Let $\delta_i=1$ for the trivial character and zero otherwise.

Use [Harcos and Thorner, §3.1, pp. 6–7](https://arxiv.org/pdf/2303.16889#page=6) in degree one. The pole-cleared functions

$$
J_i(s)=[s(s-1)]^{\delta_i}G_i(s)L_i(s)
$$

are entire of order one, have all zeros in the open strip and satisfy completed reflection. Replacing $s(1-s)$ by $s(s-1)$ changes only a constant sign. Here $G_i$ includes the discriminant and conductor scale. A finite-order archimedean character is trivial or sign at a real place and trivial at a complex place. Thus its gamma shifts are $0$ or $1$, using [duplication](https://dlmf.nist.gov/5.5#E5) to write $\Gamma_{\mathbb C}(s)=\Gamma_{\mathbb R}(s)\Gamma_{\mathbb R}(s+1)$. In particular these factors are units on $\Re s>0$.

It follows that the only possible boundary order on $\Re s=1$ is $-\sum_i n_i\delta_i$ at $1$. Frobenius reciprocity gives $\sum_i n_i\delta_i=b$, proving the formula for $P_\rho$. Order one gives $\log^+|J_i(s)|=O_i((1+|s|)^{3/2})$, and removing the pole polynomial at large height preserves the bound. The Hecke log Euler series converges absolutely for $\Re s>1$ since the local character values have modulus at most one and at most $[K^{H_i}:\mathbb Q]$ prime ideals lie over each rational prime. Thus (2) applies to each $J_i(1/2+z)$.

### What cancels in a signed product

Put $J_\rho=\prod_i J_i^{n_i}$. It has no zero or pole outside the strip. Inside, its signed order is that of $L(s,\rho)$, since the other factors are units there. Multiplying the reflection identities shows that the signed order at $s$ equals that at $1-\bar s$. In particular the positive orders reflect, even if some other orders are negative.

For the full readout assume strip holomorphy of $L(s,\rho)$. A sufficient way to prove both holomorphy and the selected match is $L(s,\rho)=u(s)V(s)$ on a set with an interior accumulation point, for a unit $u$ on the **whole** strip. Meromorphic uniqueness then gives this identity throughout the strip and excludes every strip pole. All net orders are now nonnegative, so $J_\rho$ extends across the canceled factors as an entire function. Its centered divisor has precisely the masses in §1 for a matched $m$.

For a zero $s$ its mass is $\sum_i n_i\operatorname{ord}_s J_i$. Use this pointwise sum of multiplicities before forming the measure. For each fixed $B>1/2$ the total weighted sum is absolutely controlled by $\sum_i |n_i|\int W_B\,d\mu_i<\infty$, where $\mu_i$ is the centered counting measure of $J_i$. Therefore we can add the identities (2) with their signs to get

$$
\Re\frac{J_\rho'}{J_\rho}(1/2+B)
=\sum_i n_i\Re\frac{J_i'}{J_i}(1/2+B)
=\int W_B\,d\mu_m .
$$

This avoids any growth estimate for the reciprocal of a Hecke function near its zeros. Use the left side at $B_j$ for $f_M$. Equations (3)–(6) apply directly with $c_\rho,P_\rho$ because only inputs 1 and 2 were used for (5). Thus $a_M$ uses the finite data of $\rho$ itself. The finite statistic depends only on the traces and $b$, so it is independent of the Brauer decomposition. The full reading is independent as well by (2) for the resulting divisor.

For a direct sum of induced one-dimensional characters all $n_i$ can be taken nonnegative, so holomorphy in the strip follows from the Hecke factors. In particular a permutation representation on $\mathcal G/H$ gives the Dedekind zeta function of $K^H$. More generally the same holomorphy follows if a positive integer multiple of the character has such a decomposition, since any pole would persist in that power. For arbitrary signed decompositions, strip holomorphy or the stated match remains essential to this readout argument. No general Artin holomorphy conjecture is inferred.

## 7. The readout and reflection contracts

For **WX-05**, choose the arithmetic realization once per object. A construction using §2 on some objects and §6 on the others is valid. In each case use the following six fields of [AxisReadout](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHMovingAnchor.lean#L52-L60).

| Field | Construction for this $m$ |
|---|---|
| `divisor` | The single measure $\mu_m$ of §1, identified with the completed divisor in §3 or §6 |
| `grows` | $b_M(m,j)=B_j=5/2+2j$ tends to infinity |
| `atom` | Each off-line mark or its same-height reflection has mass at least one at the positive centered abscissa |
| `support` | The countable set of centered marks has null complement |
| `integrable` | Equation (2) dominates each nonnegative off-axis kernel, already at $j=0$ |
| `gap` | Split (2) into $x=0$ and $x\ne0$, then apply (6) to the first piece |

Explicitly, all marks have $x<B_j$, so for **every** $j$

$$
f_M(m,j)-a_M(m,j)=
\int \mathbf 1_{x\ne0}\frac{B_j-x}{(B_j-x)^2+y^2}\,d\mu_m(x,y)
=\int \mathrm{axisKernel}(B_j,p)\,d\mu_m(p).
$$

This is the input to [strip_odd_readout](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXFirst.lean#L72-L80) with `H = F.motivic`. The proof goes directly through `CenteredDivisor`. Equation (5) gives the limit required in [OddReconstruction](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHPrimeTest.lean#L23-L29) for matching divisor data. Its additional [global PLSI adapter](../langlands-assembly/LanglandsAssembly/PoissonLelongTopLevel.lean#L21-L29), including the weak evolution identities, is outside this construction.

The retained [WX-07 problem](URH_WX_TASKS/WX-07_Motivic_Sparse_Bound.txt) uses exactly $b_M,f_M,a_M$ above. It still asks, for each $m$ and each $J$, for some $j\ge J$ with $B_j(f_M(m,j)-a_M(m,j))\le1$.

For **WX-I05**, either (1) or a strip identity suffices. If $T$ is a holomorphic unit times $V$ on the strip and $T(s)=\omega\overline{T(1-\bar s)}$ there, any left mark gives the witness $1-\bar s$ immediately. Inputs 1 and 3 supply this with $T=GL$. The boundary list, growth and prime limit play no role in this implication. Neither the finite comparison nor this strip identity is supplied for all $m$ by the family declaration. The active WX-I07 image and energy hypotheses remain separate.

The [Grand construction](URH_WX04_PRELEAN.md) counts roots of finite Taylor polynomials of the completed function. Formula (4) uses point evaluations from the finite part and pole polynomial. On common data with identical critical multiplicities, both compact-test limits agree by their common trace formula. Their finite statistics may differ in sign, as §8 illustrates.

## 8. Check with an Euler factor having both kinds of zeros

This example tests the construction on a legal strip family. Membership in the selected family is unknown. Put $\lambda=\log 2$, choose $0<a<1/2$ and let $A$ be the multiset $(-a,0,0,a)$. Take

$$
V(s)=L(s)=\prod_{\alpha\in A}(1-2^{1/2+\alpha-s}),\qquad
Q=16,\qquad G(s)=Q^{s/2}.
$$

There are no gamma shifts or boundary orders. The log Euler coefficients vanish except at $q=2^k$, where $c(2^k)=-\sum_{\alpha\in A}2^{k(1/2+\alpha)}/k$. The log series converges absolutely for $\Re s>1$. The product is bounded in the required band and

$$
H(z)=2\prod_{\alpha\in A}2\sinh\big(\lambda(z-\alpha)/2\big).
$$

It obeys the reflection identity with $\omega=1$. At every height $2\pi k/\lambda$ for $k\in\mathbb Z$ there is a double zero on the axis and simple zeros at $x=\pm a$. In particular (5) counts the central height with weight two even when off-line zeros have **the same ordinate**.

Applying (2) just to the two central factors (the same construction with $A=(0,0)$ and $Q=4$) gives the critical sum $\lambda\coth(\lambda B/2)$. This equals (6) for the four-factor example by (5). Direct differentiation of the four factors gives

$$
f_M-a_M=\frac{\lambda}{2}\left[
\coth\big(\lambda(B-a)/2\big)+\coth\big(\lambda(B+a)/2\big)\right]>\lambda .
$$

Since $(5/2)\log 2>1$, every odd anchor fails the WX-07 budget.

### A negative finite reading with a positive limit

For $X=3$, $d=1$ and only $q=2$ has a nonzero coefficient. Up to a nonzero constant the Taylor polynomial is $1+\kappa w$, where

$$
\kappa=\frac{6\lambda}{8}\sum_{\alpha\in A} 2^{1/2+\alpha}
\ \ge\ 3\sqrt2\log 2\ >\ 5/3.
$$

Thus $U_3(s)$ is proportional to $(s-s_0)/(s+3)$ with $s_0=3(\kappa-1)/(\kappa+1)\in(3/4,3)$. On $[1/4,3/4]$,

$$
D_3'(s)=-\frac1{(s-s_0)^2}+\frac1{(s+3)^2}<0 .
$$

With $N=0$ only the grid point $t=0$ has nonzero test value in (4). The difference $D_3(3/4)-D_3(1/4)$ is negative. Hence $\mathcal P_m(3,\phi_{j,0})<0$, whereas (5) gives the strictly positive limit $2/B_j$. A finite cutoff need not inherit positivity of the critical measure.

## Source and evidence

The [task guide at f2aabf963](https://github.com/randogelist/attack-on-stokes/blob/f2aabf96346348341596a262206689e71b339c1f/DAI/URH_WX_TASKS/WX-05_Motivic_Readouts.txt) fixes the requested readout. The [revision 4 migration](https://github.com/randogelist/attack-on-stokes/blob/7a248894a0f8f9510a6cdbe0f7adc6efd41dff05/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4850-L4865) records how it relates to the active reflection problem. The paper's original Lean references were inspected at that revision.

The [prepared readout](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Selected.lean) handles the zero-free case with the constant Euler product. The [original root applications](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Check.lean) keep their explicit supplier arguments.

The [compact recovery proof](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Cauchy.lean) obtains (5) from `EulerMatch` for all continuous compactly supported tests. It uses the [same divisor](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Recovery.lean) as the full reading. The [Euler entry point](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05EulerCheck.lean) accepts the disk limit directly. [Worker 1](URH_WX_NATIVE.md) checked it via `URHWXPreleanCheck` at `46b0812e33`.

The [growth entry point](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05GrowthCheck.lean) derives the disk limit from the upper bound in §4. The [cleared-product argument](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Products.lean) also transfers it from individual factors as in §6. The [two limiting readings](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Growth.lean) are independent of the valid model chosen.

The [right-half-plane entry point](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05RightCheck.lean) uses the [residual supplier](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Right.lean) on selected objects with a strip zero. It takes the pole-cleared Euler continuation and strip match, the boundary polynomials with their orders, the conductor and gamma shifts, the sampled equation and the high-ordinate bound for $\Lambda$. The proof derives the entire completion and circle growth. For reflection alone, a [sampled equation on any strip match](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Overlap.lean) suffices. The [joint check](URH_WX_NATIVE.md) included both entry points via `URHWX05RightCheck`. Supplying the actual selected-family data and proving the sparse estimate remain open. The Artin realization of §6 remains on paper.

Revision 5 adds a [fixed-threshold comparison](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Reflection.lean) and a [shared Grand image under signed-order detection](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX05Orders.lean). The latter starts from a pointwise character bound and orthogonality. Detection only on the right still requires independent reflection. Detection on both sides allows the Grand line law to exclude a left mark directly.
