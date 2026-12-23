# Dirichlet GRH implies acceptance on the prescribed M40 tapes

**[BA-089](../../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_06.txt) · B-Tier derivation · 23 December 2026**  
[Endpoint manifest](ENDPOINTS.json) · [Project-wide index](../../endpoints/README.md)  
Paper proof conditional on Dirichlet GRH, including the conductor-one zeta function. The finite computations are reproducible with the two linked scripts. Sections 1–6 give the analytic argument. Sections 7–8 give the arithmetic and machine argument. Section 9 separates eleven supporting Leaner runs from the remaining formalization.

## 1. Statement

For integers $q\ge2$ and $t,n\ge0$ put
$$
 U_q(t)=\prod_{\substack{1\le j\le t\\qj+1\ {\rm prime}}}(qj+1)^{t-j},
 \qquad A=U_q(2n^2),\qquad B=U_q(n(n+q))^4.
$$

**Theorem.** Under Dirichlet GRH, for every such $q,n$ there exists a finite time at which the literal 40-working-state machine reaches YES on the fresh tape with unary denominator $2^A$ and the single row $(2,B)$. Both parities are allowed. The quantifiers are $\forall q,n\,\exists T$, with a new input for each pair.

**RR** is the [Universal Riemann Rebirth Resolvent](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/main.lean#L15-L26). The proof uses real shifts only. Its first step is the forward direction of a Lean equivalence. The following steps connect that result to the M40 lemmas.

| Step | Mathematical output | Evidence |
|---|---|---|
| Primitive GRH | Every RR defect vanishes at $a=3/2$ | [Leaner 2](https://github.com/randogelist/test/actions/runs/51083588230/job/157734967888) checked the equivalence for every fixed $a>1/2$. |
| Characterwise RR | The same real log derivative has both a pole sum and a prime expansion | The RR expansion and the [primitive Euler response](https://github.com/randogelist/attack-on-stokes/blob/fbcab0f830410ea0c29f02f5e8b017e46ba92f0a/attack-on-zeta/ZETA7_GDMRH_CONDITIONAL/Spine/PrimitiveEulerResponse.lean#L186-L198) use the same completion. §3 sums over the characters. |
| Moments | The integrated prime sum has the expansion (9) | [Leaner 1](https://github.com/randogelist/test/actions/runs/51412023058/job/158858522688) checked the spectral moments and uniqueness. The arithmetic moment calculation is in §4. |
| Error bounds | The progression satisfies `GridFormula` | The paper supplies the mass and shift required by the [checked grid implication](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L429-L439). |
| Comparison and execution | $A\le B$ and M40 reaches YES | [Leaner 1](https://github.com/randogelist/test/actions/runs/51407794373/job/158843829902) checked the implication from the grid and finite comparisons. |

## 2. Start at the checked RR equivalence

### 2.1. One fixed shift

Restrict the [all-character hypothesis](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/compact-4330/project/src/Statements.lean#L10-L16) to primitive characters. This gives [TheEndOfRH.DIRICHLET_GRH](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/The_end_of_rh/DirichletGRH/Statement.lean#L11-L23), including conductor one. For each primitive factor $\eta$, write $\Xi_\eta$ for [its entire completion](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean#L21-L27). The centered function and its distinct roots are
$$
 h_\eta(z)=\Xi_\eta(1/2+z)/\Xi_\eta(3),\qquad
 z_i=\beta_i+i\gamma_i,\qquad m_i=\operatorname{ord}_{z_i} h_\eta.
$$
The [root type is countable](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandDivisor.lean#L120-L132), and each mass is analytic order. [UniversalRR.full_eq_xi](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L35-L44) cancels the normalization at 3. For $a>1/2$ write
$$
 R_\eta(a)=\Re\frac{\Xi'_\eta}{\Xi_\eta}(1/2+a),\qquad
 D_\eta(a)=R_\eta(a)-\sum_{\beta_i=0}m_i\frac{a}{a^2+\gamma_i^2}.
$$
The [Lean theorem](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/main.lean#L15-L26) states, for any such fixed $a$,
$$
 \mathrm{DIRICHLET\_GRH}\ \Longleftrightarrow\
 \forall\eta\text{ primitive},\ D_\eta(a)=0.
$$
Apply it once at $a=3/2$, corresponding to $s=2$. This gives $D_\eta(3/2)=0$ for every $\eta$. The cached specialization named [three_halves](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/main.lean#L42-L45) instead sets $s=3/2$, or $a=1$. We use the general theorem.

### 2.2. One root set for every sample

The [off-line sum and witness bound](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L64-L82) give
$$
 D_\eta(a)=\sum_{\beta_i\ne0}m_i
       \frac{a-\beta_i}{(a-\beta_i)^2+\gamma_i^2}.
$$
Every term is strictly positive because $\beta_i<1/2<a$. The zero defect at $3/2$ therefore forces $\beta_i=0$ for every root. This is the content of [rr_zero_iff](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Defect.lean#L72-L80). Now apply [UniversalRR.full_expansion](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Dirichlet.lean#L60-L67) at **any** $a>1/2$ and substitute $\beta_i=0$ to get
$$
 R_\eta(a)=\sum_i m_i\frac{a}{a^2+\gamma_i^2}.\tag{1}
$$
This is a convergent sum. A central root contributes $m_i/a$. The expansion is already proved using [Primitive.order](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPrimitive.lean#L130-L150) and [Completed.rr_expansion](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Expansion.lean#L113-L123). No independent Hadamard product, nonprincipal divisor supply or identity at arbitrary imaginary heights is required.

**Why one shift suffices here.** The defect is evaluated on actual zeros and detects every off-line zero. This argument would fail for a list of arbitrary real numbers fitted to the value at two. The fixed root set in (1) supplies the subsequent moments.

## 3. Combine the two checked expansions

### 3.1. The prime response of one primitive factor

Let $f$ be the conductor of $\eta$, let $\epsilon$ be zero for an even character and one for an odd character, and put $\delta=\mathbf 1_{f=1}$. There is a direct arithmetic evaluation of (1). [Zeta7GDMRH.primitiveEulerResponse_eq_negMangoldt](https://github.com/randogelist/attack-on-stokes/blob/fbcab0f830410ea0c29f02f5e8b017e46ba92f0a/attack-on-zeta/ZETA7_GDMRH_CONDITIONAL/Spine/PrimitiveEulerResponse.lean#L186-L198) assumes primitivity and $\Re s>1$. Its left side is the complex logarithmic derivative of the [same completion](https://github.com/randogelist/attack-on-stokes/blob/fbcab0f830410ea0c29f02f5e8b017e46ba92f0a/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean#L21-L27) as in §2. Take its real part at real $s>1$ and use the [definition of the correction](https://github.com/randogelist/attack-on-stokes/blob/fbcab0f830410ea0c29f02f5e8b017e46ba92f0a/langlands-assembly/LanglandsAssembly/AHVRPNTSharpCutoffClosure.lean#L70-L75). Writing $\psi=\Gamma'/\Gamma$ gives
$$
 \begin{aligned}
 R_\eta(s-1/2)
  &=\delta\left(\frac1s+\frac1{s-1}\right)+\frac12\log(f/\pi)
    +\frac12\psi((s+\epsilon)/2)\\
  &\quad-\sum_{m\ge2}\frac{\Lambda(m)\Re\eta(m)}{m^s}.
 \end{aligned}
$$
The correction includes $\delta/s$. The theorem adds $\delta/(s-1)$ separately. The series $\sum_{m\ge2}\Lambda(m)\Re\eta(m)m^{-s}$ converges absolutely to $-\Re(L'/L)(s,\eta)$. The [companion identity](https://github.com/randogelist/attack-on-stokes/blob/fbcab0f830410ea0c29f02f5e8b017e46ba92f0a/attack-on-zeta/ZETA7_GDMRH_CONDITIONAL/Spine/PrimitiveEulerResponse.lean#L136-L140) gives the logarithmic derivative directly. This particular result uses no AHVR premise. The encompassing GDMRHCP theorem is unnecessary here.

The [general RR prime identity](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/Spine/Defect.lean#L113-L119) gives a second route through the completion factor and the logarithmically weighted Euler coefficients. The direct evaluation above avoids redoing that differentiation.

### 3.2. One countable spectrum at level $q$

Fix $q\ge2$, put $d=\varphi(q)$ and take all characters $\chi\bmod q$ with primitive inducers $\chi^*$ of conductors $f_\chi$. Form the countable set
$$
 I_q=\coprod_{\chi\bmod q}\ \coprod_{i\in\operatorname{Root}(h_{\chi^*})}
       \{1,\ldots,m_i\}.
$$
For an occurrence $\nu=(\chi,i,r)$ let $t_\nu=\gamma_i$. Repeating an ordinate $m_i$ times retains its exact mass. Characters with coincident ordinates contribute separately. Hereafter $i$ in an unqualified spectral sum indexes occurrences in $I_q$.

**The character sums below are totals, with no division by $d$.** Write $e,o$ for the even and odd counts. At $q=2$ these are $1,0$. For $q>2$ they are $d/2,d/2$ since summing $\chi(-1)$ gives $e-o=0$ by orthogonality and the primitive inducer agrees at $-1$. Exactly the principal character has conductor one. Define
$$
 D=\sum_\chi\log f_\chi,\quad C=\frac{D-d(\log\pi+\gamma_E)}2,
 \quad F(s)=-\sum_\chi\Re\frac{L'}{L}(s,\chi^*)\quad(s>1),
$$
where $\gamma_E$ is Euler's constant. Put
$$
 H_q(s)=\frac1s+\frac1{s-1}+\frac{D-d\log\pi}{2}
    +\frac e2\psi(s/2)+\frac o2\psi((s+1)/2).
$$
Sum (1) and the prime response in §3.1 over the same finite family. The nonnegative series in (1) can be grouped by character, so for every real $s>1$,
$$
 P(s):=\sum_i p_s(t_i)=H_q(s)-F(s),\qquad
 p_s(t)=\frac{s-1/2}{(s-1/2)^2+t^2}. \tag{2}
$$

### 3.3. The samples consumed by M40

| Purpose | Argument $s$ | Centered shift $a$ | Source |
|---|---|---|---|
| Spectral mass | $2$ | $3/2$ | Twice (2) |
| Moment $n\ge0$ | $n+3$ | $n+5/2$ | (2) on the same $I_q$ |
| Constant $u$ | $1$ | $1/2$ | Comparison with the mass, outside the RR shift range |

At $s=2$ we obtain
$$
 \begin{aligned}
 W&=2P(2)=\sum_i\frac3{9/4+t_i^2}=3+D-d\,g_q-2F(2),\\
 g_q&=\log\pi+\gamma_E+\frac{2o}{d}(\log2-1).
 \end{aligned} \tag{3}
$$
Indeed $\psi(1)=-\gamma_E$ and $\psi(3/2)=2-\gamma_E-2\log2$. Define $u=\sum_i p_1(t_i)$ **from the ordinates**. Since $0\le p_1(t)\le3p_2(t)$ termwise, this sum converges and $0\le u\le3W/2$. We never plug $s=1$ into (2) or into the two singular summands on its right.

Only integer arguments of (2) are used from now on. Equations (2) and (3) retain the conductor and parity conventions of the [grid proof](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L81-L101). The moments use $I_q$ directly. Section 6 identifies the corresponding weighted sums on the project’s strip zeros to reuse the existing grid theorem.

## 4. Recover the primitive prime sum by ordinary moments

With $\Lambda$ the von Mangoldt function, define
$$
 S(y)=\sum_\chi\sum_{m\le y}(y-m)\Lambda(m)\Re\chi^*(m),\qquad y\ge1.
$$
This is the project's **primitiveTotal**. For integers $s\ge2$,
$$
 \mathcal T_s S:=\int_1^\infty S(y)y^{-s-2}\,dy
 =\frac{F(s)}{s(s+1)}. \tag{4}
$$
Let $c_m=\Lambda(m)\sum_\chi\Re\chi^*(m)$. There is a compact proof of (4) using the same interval as [moment_unique](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Moments.lean#L55-L71). For $0<x\le1$,
$$
 x^3 S(1/x)=\sum_{m\ge2} c_m x^2(1-mx)_+.
$$
The [coefficient positivity theorem](https://github.com/randogelist/attack-on-stokes/blob/6fce3a46fd4164ecfaf5040c2032d6c481ac6df3/rh-red/weakpnt/RHRedWeakPNT/M149/EulerSlope.lean#L54-L70) gives $c_m\ge0$, including at primes dividing $q$. Sum [slope_expansion](https://github.com/randogelist/attack-on-stokes/blob/6fce3a46fd4164ecfaf5040c2032d6c481ac6df3/rh-red/weakpnt/RHRedWeakPNT/M149/EulerSlope.lean#L72-L98) at the primitive characters. The result is
$$
 \sum_{m\ge2}\frac{c_m}{m^2}=F(2)=-\operatorname{primitiveSlope}(q).
$$
Every summand of the compact profile is continuous on $[0,1]$ and vanishes at zero. Its absolute value is at most $c_m/m^2$ since it vanishes for $x\ge1/m$. The very same series therefore proves uniform convergence, continuity at zero and the validity of termwise integration. For $s=n+3$,
$$
 \int_0^1 x^{n+2}(1-mx)_+\,dx
 =\int_0^{1/m}(x^{s-1}-mx^s)\,dx
 =\frac{m^{-s}}{s(s+1)}.
$$
Thus the ordinary $n$th moment of this compact profile is exactly $F(s)/[s(s+1)]$ by §3.1. For (4) at $s=2$ as well, integrate $(y-m)_+$ against $y^{-s-2}$ directly. Absolute convergence follows from $\sum_{m\ge2}|c_m|m^{-s}<\infty$.

### 4.1. The elementary terms

Write $b_j=e$ for even $j$ and $b_j=o$ for odd $j$. Set
$$
 c_0=-1+C-o\log2,\qquad c_{-1}=-\frac32+C+e(1-\log2).
$$
Put
$$
 B_0=c_0+u,\quad B_{-1}=c_{-1}+W/2,\quad
 T(y)=\sum_{j\ge2}\frac{b_j y^{1-j}}{j(j-1)}.
$$
The series is uniformly convergent on $[1,\infty)$ and $0\le T(y)\le d/y$ by telescoping. The fixed correction is
$$
 R(y)=y[(1-e)(\log y-1)+B_0]+o\cdot(\log y+1)-B_{-1}-T(y). \tag{5}
$$
No coefficient in this expression is fitted to the desired inequality.

For the gamma terms use [ZetaWord.arch_series_nonneg](https://github.com/randogelist/attack-on-stokes/blob/91765e6dc1016d121ed8514c7b149fedbf53a48c/urh-zeta-word/ZetaWord/Spine/Digamma.lean#L104-L112) at $v/2$ and divide by two. With the [digamma values and recurrence](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/SpecialFunctions/Gamma/Digamma.lean#L47-L58), for $v>0$ this gives
$$
 V(v)=\sum_{r\ge1}\frac{v}{2r(2r+v)}
     =\frac{\psi(1+v/2)+\gamma_E}{2},\qquad
 \frac{\psi(v/2)+\gamma_E}{2}=V(v)-\frac1v .
$$
Thus $H_q(s)=1/(s-1)+(1-e)/s-o/(s+1)+C+eV(s)+oV(s+1)$. Apply the following two termwise identities.
$$
 \begin{aligned}
 \frac{V(s)}{s(s+1)}
 &=\sum_{r\ge1}\frac{1/(s+1)-1/(s+2r)}{2r(2r-1)},\\
 \frac{V(s+1)}{s(s+1)}
 &=\sum_{r\ge1}\frac{1/s-1/(s+2r+1)}{2r(2r+1)}.
 \end{aligned}
$$
All series are absolutely convergent. The second row's coefficients sum to $V(1)=1-\log2$. Those in the first sum to $\log2$, since both sets together sum to $\sum_{j\ge2}1/[j(j-1)]=1$. Collecting terms gives
$$
 \begin{aligned}
 \frac{H_q(s)}{s(s+1)}
  &=\frac{1}{2(s-1)}+\frac{1-e}{s^2}+\frac{c_0-(1-e)}s\\
  &\quad+\frac{o}{(s+1)^2}+\frac{o-c_{-1}}{s+1}
    -\sum_{j\ge2}\frac{b_j}{j(j-1)(s+j)} .
 \end{aligned}
$$
For $v=1,0,-1,-2,\ldots$ we have $\mathcal T_s(y^{v+1})=1/(s-v)$ and $\mathcal T_s(y^{v+1}\log y)=1/(s-v)^2$. Substituting (5) now yields
$$
 \mathcal T_s\big(y^2/2+R(y)\big)
 =\frac{H_q(s)}{s(s+1)}+\frac{u}{s}-\frac{W/2}{s+1}.
$$
By (2) and (4),
$$
 \mathcal T_s\big(y^2/2+R(y)-S(y)\big)
 =\sum_i\left(\frac{p_s(t_i)}{s(s+1)}
          +\frac{p_1(t_i)}s-\frac{p_2(t_i)}{s+1}\right). \tag{6}
$$

### 4.2. The spectral terms and uniqueness

Put $\rho=1/2+it$, $w(t)=2p_2(t)$, and
$$
 K_t(x)=\Re\frac{x^{2-\rho}}{\rho(\rho+1)}\quad(0<x\le1),\qquad K_t(0)=0.
$$
The first inequality below follows by squaring and using $\Re\rho=1/2$. The second follows by applying the first to the denominator.
$$
 |\rho+1|\le3|\rho|,\qquad
 |K_t(x)|\le x^{3/2}\frac3{|\rho+1|^2}=x^{3/2}w(t). \tag{7}
$$
It follows that $\sum_i K_{t_i}$ converges uniformly to a continuous function on $[0,1]$. For $s=n+3$, $n\ge0$,
$$
 \int_0^1 x^n K_t(x)\,dx
 =\Re\frac{1}{(s-\rho)\rho(\rho+1)}
 =\frac{p_s(t)}{s(s+1)}+\frac{p_1(t)}s-\frac{p_2(t)}{s+1}. \tag{8}
$$
For the last identity, decompose the fraction into
$1/[(s-\rho)s(s+1)]+1/(\rho s)-1/[(\rho+1)(s+1)]$ before taking real parts.

**Use the existing sequence theorem unchanged.** [moment_wave](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Resolvent.lean#L79-L109) proves (8) for one ordinate. [moment_spectrum](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Resolvent.lean#L124-L149) uses a sequence indexed by $\mathbb N$. Here is a short proof that $I_q$ is countably infinite, using only the same samples.

For integers $s\ge6$, $F(s+2)\le F(s)$ by the nonnegative coefficients in §4. The [shift by two for the gamma factor](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recurrence.lean#L24-L43), equivalently the digamma recurrence, yields
$$
 H_q(s+2)-H_q(s)=\frac e s+\frac o{s+1}
 -\frac2{s(s+2)}-\frac2{(s-1)(s+1)}>0.
$$
Indeed $e+o=d\ge1$. After multiplication by $s+1$ the two losses together are at most $2/s+2/(s-1)<1$. By (2) we have $P(s+2)>P(s)$. In particular $P(8)>P(6)\ge0$. If $I_q$ had finite cardinality $N$, we would have $P(8+2k)\le N/(15/2+2k)$ for every $k$, contradicting $P(8+2k)\ge P(8)>0$.

Choose a bijection $\mathbb N\to I_q$ and let $\gamma$ be its ordinate sequence. The weight sum for $\gamma$ is $W$ by (3). Reindexing (8) therefore permits direct use of the checked continuity and moment theorems with every multiplicity intact.

Define $f(0)=0$ and for $0<x\le1$ let
$$
 f(x)=x^3\big[y^2/2+R(y)-S(y)\big],\qquad y=1/x.
$$
This is continuous. The compact prime sum is continuous by §4, the tail in (5) converges uniformly, and $R(y)=O_q(y\log(2y))$ as $y$ tends to infinity. Changing variables gives
$$
 \int_0^1 x^n f(x)\,dx
 =\mathcal T_{n+3}\big(y^2/2+R-S\big)
 =\int_0^1 x^n\sum_i K_{t_i}(x)\,dx.
$$
The exponent $n+3$ comes from $x^3$ and the Jacobian $y^{-2}$. Termwise integration is justified by (7). Thus the continuous difference $h=f-\sum_i K_{t_i}$ integrates to zero against every polynomial. Uniform approximation of $h$ by polynomials gives $\int_0^1 h^2=0$, so $h$ vanishes everywhere. Evaluating at $x=1/y$ yields
$$
 S(y)=y^2/2+R(y)-\sum_i\Re\frac{y^{\rho_i+1}}{\rho_i(\rho_i+1)},
 \qquad \rho_i=1/2+it_i,\quad y\ge1. \tag{9}
$$
The absolute sum of the spectral terms is at most $y^{3/2} W$. This derives the integrated formula from ordinary real moments without a Perron contour shift.

## 5. Bound the constants at the precision the existing grid proof uses

At this stage (3) is exactly the scalar expression bounded by [hadamardTotal_le](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L127-L142). Its only analytic input is supplied by [characterEstimates](https://github.com/randogelist/attack-on-stokes/blob/6fce3a46fd4164ecfaf5040c2032d6c481ac6df3/rh-red/weakpnt/RHRedWeakPNT/M149/Reduction.lean#L13-L19). The latter gives $\log\pi+\gamma_E\ge1.721$, $F(2)\ge0.5$ for $q=2$ and $F(2)\ge0$ for $q\ge3$. The [conductor estimate](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L109-L126) uses the principal conductor one to give $D\le(d-1)\log q$. Thus $g_q\ge1.414$ when $q>2$. Substitution gives
$$
 0\le W\le d\,Z_q,\qquad
 Z_q=\begin{cases}
 0.30 & q=2,\\
 \log q-1.414+(3-\log q)/d & q>2.
 \end{cases} \tag{10}
$$
In the exceptional case the upper bound before rounding is $3-1.721-1=0.279$.

To bound the constants in (5), use the same sample at two. Put $J=3+D-dg_q$. From (3) we have $0\le W\le J\le3+d\log q$. The identity $J=3+2C+2o(1-\log2)$ gives
$$
 B_0=u+J/2-5/2-o,\qquad
 B_{-1}=(J+W)/2-3+(e-o)(1-\log2).
$$
Since $u\le3W/2$ and $0\le o\le e\le d$, we get
$$
 -5/2-d\le B_0\le 2J-5/2,\qquad
 -3\le B_{-1}\le d(1+\log q).
$$
In particular $|1-e|\le d$, $|B_0|\le d(6+3\log q)$, and $|B_{-1}|\le d(4+\log q)$. This uses the sign of $F(2)$ alone for general $q$.

For $y\ge8$, the first term of (5) has absolute value at most $dy(7+3\log q+\log y)$. For the rest, use $\log y\le2(\sqrt y-1)$ and $T(y)\le d/y$ to obtain
$$
 |o\cdot(\log y+1)-B_{-1}-T(y)|\le d\sqrt y(26+\log q).
$$
There is ample slack in this second bound. The constants above match the arithmetic proof already in the project.

## 6. Pass from primitive characters to the progression

Let
$$
 P_q(y)=\sum_{p\equiv1\bmod q}(y-p)_+\log p,\qquad
 Q_q(y)=\sum_{\substack{p^k\equiv1\bmod q\\ k\ge2}}(y-p^k)_+\log p ,
$$
where $p$ runs over primes. Switching from $\chi^*$ to $\chi$ in $S$ gives $d(P_q+Q_q)$ by character orthogonality. Only powers of primes dividing $q$ change. Their absolute contribution is at most
$$
 dy\sum_{p\mid q}\left\lfloor\frac{\log y}{\log p}\right\rfloor\log p
 \le dy\,\frac{\log q}{\log2}\log y.
$$
Here each affected character value is replaced by zero. Equations (5), (7), (9) and (10), followed by division by $d$, prove
$$
 \left|P_q(y)+Q_q(y)-\frac{y^2}{2d}\right|
 \le y^{3/2}\big[ Z_q+E_q(y)\big],\qquad y\ge8,
 \tag{11}
$$
$$
 E_q(y)=
 \frac{7+3\log q+(1+\log q/\log2)\log y}{\sqrt y}
 +\frac{26+\log q}{y}.
$$
At $y=qt+1$ this is exactly [GridFormula](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/RHRed/GIGAGP/M149Proof/ForwardExtra.lean#L80). This establishes the bound directly on paper.

### 6.1. Reuse the checked grid implication

The [grid implication](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L429-L439) also gives a shorter formal route. Its zero type [StripZero](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L27-L45) uses all characters at level $q$, with multiplicity attached to each distinct zero. The following identification supplies the required normalization.

* For a fixed $\chi$ put $\rho=1/2+z$. The completion has [all its zeros in the open strip](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPrimitive.lean#L67-L72). [DirichletAllLevels.strip_iff](https://github.com/randogelist/attack-on-stokes/blob/b4d8b4b8490fde2de7aadf0ca230e741a0f8fbe6/The_end_of_rh/TheEndOfRH/LiteratureRH/Descent/DirichletAllLevels.lean#L27-L44) and [twistedCompletion_zero_iff at zero twist](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeTwist.lean#L110-L120) give a bijection between the level zeros and the centered roots for $\chi^*$. [DirichletPrimitiveOrders.order](https://github.com/randogelist/attack-on-stokes/blob/b4d8b4b8490fde2de7aadf0ca230e741a0f8fbe6/The_end_of_rh/TheEndOfRH/LiteratureRH/Descent/DirichletPrimitiveOrders.lean#L31-L53) gives equal meromorphic orders for the two $L$-functions. Both are analytic there, so their analytic orders agree.
* Under the GRH hypothesis, $\Re\rho=1/2$. Apply [lFunction_order_eq_multiplicity](https://github.com/randogelist/attack-on-stokes/blob/2d7daa20aabfb89b618fd04e6f6fdd90ffe02723/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeOrderTransfer.lean#L38-L47) to $\chi^*$. It identifies the primitive analytic order with the [multiplicity of its completion](https://github.com/randogelist/attack-on-stokes/blob/2d7daa20aabfb89b618fd04e6f6fdd90ffe02723/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeZeros.lean#L29-L32), even at $\rho=1/2$. The [primitive order theorem](https://github.com/randogelist/attack-on-stokes/blob/63987f688f6ec3f4a23125f799b13af56a1c05d5/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AHVRPNTOrders.lean#L14-L26) gives this step directly in the meromorphic-order convention of the preceding result after applying `untop₀`. Its proof only needs the primitive factor and the line condition.
* [Primitive.normalization](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXGrandPrimitive.lean#L26-L32) equates this completion with $\Xi_{\chi^*}$. Multiplication by $1/\Xi_{\chi^*}(3)\ne0$ and translation by $1/2$ preserve the order by [analyticOrderAt_mul](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Analytic/Order.lean#L509-L517) and [analyticOrderAt_comp_of_deriv_ne_zero](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Analytic/Order.lean#L573-L580). Hence $m_i=\operatorname{analyticOrderNatAt}(L(\,\cdot\,,\chi),\rho)$.
* Group the $m_i$ equal terms in $I_q$ over each distinct pair $(\chi,\rho)$. Equations (3) and (7) ensure absolute convergence. The resulting mass and wave sums are exactly the sums of `hadamardWeight` and `zeroTerm` in the project.

Consequently (3) gives [HadamardIdentity](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L98-L107). Equation (9) with (5) gives [PerronEstimates.shift](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L386-L391) with **one pair for each modulus**, $k=1-e$ and $b=B_0$. After subtracting $y[k(\log y-1)+b]$, the remaining expression is exactly $o(\log y+1)-B_{-1}-T(y)$, bounded in §5 for every $y\ge8$.

Under the fixed GRH hypothesis, these two inputs and `characterEstimates` feed `gridFormula_of_dirichlet`. Its proof already includes `zeroSum_bound`, `imprimitive_bound` and `level_projection`. Only its arithmetic conclusion is used here.

## 7. From the grid estimate to the prime products

For $n\le q$, monotonicity of $U_q$ and $U_q\ge1$ give $A\le B$. Suppose $n>q$, and set
$$
 Y=qn(n+q),\quad X=2qn^2,\quad y=Y+1,\quad x=X+1.
$$
We have $8\le Y<X<2Y$ and $P_q(qt+1)=q\log U_q(t)$. It suffices to show $P_q(x)\le4P_q(y)$.

### 7.1. Prime powers

Write $\Psi(z)=\sum_{m\le z}\Lambda(m)$ and $\theta(z)=\sum_{p\le z}\log p$. The elementary bound $\Psi(z)\le1.387z$ follows from $\operatorname{lcm}(1,\ldots,N)\le4^N$. To see this by induction, let $m=\lceil N/2\rceil$ for $N\ge2$. The lcm through $N$ divides $\binom{N}{m}$ times the lcm through $m$. Whenever $p^k$ is the highest power at most $N$ and exceeds $m$, the preceding power is at most $m$, and the $p^k$ term in Legendre's formula for the binomial valuation contributes one. Now use $\binom{N}{m}\le2^{N-1}$, from the two equal central terms for odd $N$ and Pascal's identity for even $N$.

For $r\ge1$, $\lfloor r/2\rfloor+\lfloor r/3\rfloor+\lfloor r/5\rfloor\ge r-1$ by checking $1$ to $30$ and translating by $30$. Applying this at each prime to its largest exponent gives, for $z\ge1$,
$$
 \Psi(z)-\theta(z)\le\Psi(z^{1/2})+\Psi(z^{1/3})+\Psi(z^{1/5})
 \le1.387z^{1/2}+3.5z^{1/3}.
$$
The final bound holds also below one. Integrating bounds $Q_q(y)$ by $y^{3/2}[(2/3)1.387+(3/4)3.5y^{-1/6}]$. Since $Q_q(x)\ge Q_q(y)$, the loss $4Q_q(y)-Q_q(x)$ is at most $3Q_q(y)$. After division by $4y^{3/2}+x^{3/2}$ the loss is at most
$$
 L(Y)=0.555+1.575Y^{-1/6}.
$$

### 7.2. The large range and the 98 margins

Define
$$
 M(Y,X)=\frac{4Y^2-X^2}{2(4Y^{3/2}+X^{3/2})}.
$$
Increasing both arguments by one increases this ratio, since $M$ is $\sqrt Y$ times a nonnegative decreasing function of $X/Y\in[1,2]$, and $(X+1)/(Y+1)\le X/Y$. Also $E_q$ is decreasing on $[8,\infty)$ by differentiation. Subtract the upper inequality (11) at $x$ from four times the lower inequality at $y$. By §7.1 it suffices that
$$
 Z_q+E_q(Y)+L(Y)\le M(Y,X)/d. \tag{12}
$$

For $q\ge100$, use $\sqrt Y\le\sqrt X=\sqrt{2q}\,n$ in the denominator of $M$. This gives
$$
 M(Y,X)\ge q\sqrt q\,\frac{2(2n+q)}{\sqrt2(6n+4q)}
 \ge 0.424\,q\sqrt q.
$$
The second step uses $n\ge q$. Because $Y\ge q^3$, we have $L(Y)\le0.7125$ and
$$
 E_q(Y)\le \frac{7+6\log q+3(\log q)^2/\log2}{q^{3/2}}
           +\frac{26+\log q}{q^3}<0.127.
$$
Both terms decrease for $q\ge100$ and the endpoint uses $\log100<4.606$. Here $Z_q\le\log q-1.414$. The function $0.424\sqrt q-\log q$ is increasing in this range. Checking (12) at the resulting worst bound $q=100$ suffices, using $d\le q$.

For $2\le q<100$ and $n\ge256$ take $Y_0=q\,256(256+q)$. The bounds $\sqrt Y\le(n+q/2)\sqrt q$ and $\sqrt X\le1.415(n+q/2)\sqrt q$ give
$$
 M(Y,X)\ge \frac{4q\sqrt q}{4(1+q/256)+2(1.415)}=:M_0(q).
$$
Indeed $4Y^2-X^2=8q^3 n^2(n+q/2)$. Check $M_0(q)/d-Z_q-E_q(Y_0)-L(Y_0)>0$ for the 98 moduli. The accompanying [rational check](rr-margins.py) gives a smallest certified lower bound of **0.02081049 at $q=3$**. It uses integer lower bounds for square and sixth roots with denominator $10^8$. For a logarithm it first extracts powers of two, then for $1\le v\le2$ uses $t=(v-1)/(v+1)$ and
$$
 0\le \log v-2\sum_{j=0}^{15}\frac{t^{2j+1}}{2j+1}
 \le\frac{2t^{33}}{33(1-t^2)}.
$$
All comparisons are rational. This is a separate replay of the small-modulus argument in [SmallMargins.lean](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/RHRed/GIGAGP/M149Proof/SmallMargins.lean).

### 7.3. The bounded pairs

The remaining cases are $2\le q<100$, $q<n<256$. For each prime $p=qj+1$ put $a_j=\lfloor\log_2(p^8)\rfloor$, computed by bit length. Sum $(t-j)a_j$ over contributing indices to obtain $\ell(t)$, and use $a_j+1$ instead for $h(t)$. Then
$$
 \ell(t)\le 8\log_2 U_q(t)\le h(t).
$$
The [integer check](../m149/check-weights.cjs) sieves the full range and tests $4\ell(n(n+q))-h(2n^2)\ge0$. All **20,041** pairs passed, with minimum integer gap **4,439 at $(2,3)$**. Exactly 9,996 pairs had matched parity. This completes $A\le B$ for every input pair.

## 8. The 40-state conclusion

The fresh tape contains $2^A$ live marks, a bar, two live marks, a colon, $B$ live marks, and a final bar. The codes are 001, 010 and 011 for live, bar and colon. The starting head scans the first bit in state zero.

The [checked singleton invariant](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/RHRed/GIGAGP/M40/Singleton.lean#L38-L62) consumes one exponent mark per trial. With $2^a$ live denominator marks, a positive $a$ leads to $2^{a-1}$ marks, and a single survivor is restored on every further trial. The finish path reaches YES when the exponent is exhausted and one mark remains. Induction on the remaining exponent gives acceptance whenever $a\le b$ on the tape with denominator $2^a$ and row $(2,b)$. Substitute $a=A$, $b=B$.

**This proves the conditional implication on paper.** Generating $q,n,A,B$ and writing the tapes is external. The theorem concerns fresh inputs only and requires no M149 machine theorem.

## 9. Lean boundary and reproducibility

### Which results have already been checked?

| Job | What BA-089 can use |
|---|---|
| [E02 · 51083588230](https://github.com/randogelist/test/actions/runs/51083588230/job/157734967888) | [UniversalRR](https://github.com/randogelist/attack-on-stokes/blob/8852ae32e986c46d6ca8613c31f433f2164ef37f/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT/main.lean#L15-L26) and the full pole expansion. All 13 printed reports use only `propext`, `Classical.choice` and `Quot.sound`. |
| [E01 · 48942189262](https://github.com/randogelist/test/actions/runs/48942189262/job/150529604722) | [Primitive Euler response](https://github.com/randogelist/attack-on-stokes/blob/fbcab0f830410ea0c29f02f5e8b017e46ba92f0a/attack-on-zeta/ZETA7_GDMRH_CONDITIONAL/Spine/PrimitiveEulerResponse.lean#L186-L198) for the same completion. This [printed declaration](https://github.com/randogelist/attack-on-stokes/blob/fbcab0f830410ea0c29f02f5e8b017e46ba92f0a/attack-on-zeta/ZETA7_GDMRH_CONDITIONAL/GDMRHCP.lean#L81-L82) has only those three axioms. |
| [E01 · 51405292483](https://github.com/randogelist/test/actions/runs/51405292483/job/158835236968) | [Positivity and the sum at two](https://github.com/randogelist/attack-on-stokes/blob/6fce3a46fd4164ecfaf5040c2032d6c481ac6df3/rh-red/weakpnt/RHRedWeakPNT/M149/EulerSlope.lean#L54-L105) supply the arithmetic majorant. [characterEstimates](https://github.com/randogelist/attack-on-stokes/blob/6fce3a46fd4164ecfaf5040c2032d6c481ac6df3/rh-red/weakpnt/RHRedWeakPNT/M149/Reduction.lean#L13-L14) supplies the numerical estimates. |
| [E01 · 51037697423](https://github.com/randogelist/test/actions/runs/51037697423/job/157577788745) | [arch_series_nonneg](https://github.com/randogelist/attack-on-stokes/blob/91765e6dc1016d121ed8514c7b149fedbf53a48c/urh-zeta-word/ZetaWord/Spine/Digamma.lean#L104-L112) gives the gamma series. It is [used in the proof of arch_positive](https://github.com/randogelist/attack-on-stokes/blob/91765e6dc1016d121ed8514c7b149fedbf53a48c/urh-zeta-word/ZetaWord/Spine/Arch.lean#L88-L112). The job printed the axiom report for `arch_positive`. |
| [E06 · 50607483648](https://github.com/randogelist/test/actions/runs/50607483648/job/156156080553) | [gamma_slope_step](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Recurrence.lean#L24-L43) gives the recurrence in §4.2. The [number-field tent calculation](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Tent.lean#L134-L179) uses paired coefficients and a different sequence of moments. It cannot supply (4) directly. |
| [E01 · 51412023058](https://github.com/randogelist/test/actions/runs/51412023058/job/158858522688) | [moment_spectrum](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Resolvent.lean#L124-L149) and [moment_unique](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Moments.lean#L55-L71). |
| [E08 · 51080299901](https://github.com/randogelist/test/actions/runs/51080299901/job/157723537011) | [DirichletPrimitiveOrders.order](https://github.com/randogelist/attack-on-stokes/blob/b4d8b4b8490fde2de7aadf0ca230e741a0f8fbe6/The_end_of_rh/TheEndOfRH/LiteratureRH/Descent/DirichletPrimitiveOrders.lean#L31-L53) preserves orders on descent to primitive characters. |
| [E01 · 48947914024](https://github.com/randogelist/test/actions/runs/48947914024/job/150548081753) | [A34](https://github.com/randogelist/attack-on-stokes/blob/2d7daa20aabfb89b618fd04e6f6fdd90ffe02723/LeanCutout/CompilePackets/AHVRPNT/AHVRPNTChecks/A34.lean#L1-L3) checks the signature of [lFunction_order_eq_multiplicity](https://github.com/randogelist/attack-on-stokes/blob/2d7daa20aabfb89b618fd04e6f6fdd90ffe02723/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeOrderTransfer.lean#L38-L47) for primitive characters on the line. |
| [E08 · 51096291856](https://github.com/randogelist/test/actions/runs/51096291856/job/157779438692) | [AHVRPNTOrders.primitive](https://github.com/randogelist/attack-on-stokes/blob/63987f688f6ec3f4a23125f799b13af56a1c05d5/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/AHVRPNTOrders.lean#L14-L26) converts the primitive meromorphic order to completion multiplicity. Its printed report uses only the three standard axioms. |
| [E01 · 51403585316](https://github.com/randogelist/test/actions/runs/51403585316/job/158829237775) | [gridFormula_of_dirichlet](https://github.com/randogelist/attack-on-stokes/blob/48fc651fb9f04834ef78c4c58226af1e595ed817/rh-red/weakpnt/RHRedWeakPNT/M149/ZeroFormula.lean#L429-L439) contains the projection and error estimates. It requires the two identities supplied on paper in §6.1. |
| [E01 · 51407794373](https://github.com/randogelist/test/actions/runs/51407794373/job/158843829902) | [yes_of_grid](https://github.com/randogelist/attack-on-stokes/blob/f80266a755d94ada7b0b513579903e967b084739/rh-red/weakpnt/RHRedWeakPNT/M40/Direct.lean#L27-L39) uses the grid and finite comparisons. The [native finite check](https://github.com/randogelist/attack-on-stokes/blob/f80266a755d94ada7b0b513579903e967b084739/rh-red/weakpnt/RHRedWeakPNT/M149/ArithmeticChecks.lean#L12-L17) adds a `native_decide` axiom to the earlier `allYes_of_grh`. |

### What remains to formalize

1. **Sum the responses and identify the zeros.** Prove (2)–(3) with the actual parity counts and the conductor-one term. Transfer multiplicities through normalization and translation as in §6.1. This yields `HadamardIdentity` under the given GRH hypothesis.
2. **Match the compact moments.** Formalize the prime profile, the two rational gamma identities and the sequence reindexing. Use the existing moment theorems to obtain (9). With the coefficient bounds of §5, take $k=1-e$ and $b=B_0$ in `PerronEstimates.shift`.
3. **Compose the checked implications.** Once those two inputs exist as Lean terms, the remaining application has the following form. Here `hfinite` is the explicit finite premise or its native proof.

```lean
GPArithmetic.M40.yes_of_grid
  (GPArithmetic.M149.gridFormula_of_dirichlet hh
    GPArithmetic.M149.characterEstimates hp grh) hfinite
```

This application is a proposed proof term. The [endpoint manifest](ENDPOINTS.json) binds the eleven supporting jobs to their own sources and distinguishes declarations with individual axiom reports from imported lemmas. The [machine results](../LEANER_MACHINE_RESULTS.md) record the older conditional theorem. There is no single checked Lean declaration for the full implication from GRH alone. BA-089 remains a conditional B-Tier derivation.

Run `python rr-margins.py` and `node ../m149/check-weights.cjs` from this folder to reproduce the rational and integer checks. The analytic calculation adapts the project's [integrated formula](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/m149/forward/forward.md#L57) to total sums and the existing [grid constants](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/RHRed/GIGAGP/M149Proof/Forward.lean#L37-L47).
