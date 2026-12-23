# Dirichlet GRH implies acceptance on the prescribed M40 tapes

**[BA-089](../../ENDPOINTS_BY_TIER_CURRENT_SUPPLEMENT_06.txt) · B-Tier derivation · 23 December 2026**  
[Endpoint manifest](ENDPOINTS.json) · [Project-wide index](../../endpoints/README.md)  
Paper proof conditional on Dirichlet GRH, including the conductor-one zeta function. The finite computations are reproducible with the two linked scripts. Sections 1–6 give the analytic argument. Sections 7–8 give the arithmetic and machine argument. Section 9 records what Leaner 1 checked.

## 1. Statement

For integers $q\ge2$ and $t,n\ge0$ put
$$
 U_q(t)=\prod_{\substack{1\le j\le t\\qj+1\ {\rm prime}}}(qj+1)^{t-j},
 \qquad A=U_q(2n^2),\qquad B=U_q(n(n+q))^4.
$$

**Theorem.** Under Dirichlet GRH, for every such $q,n$ there exists a finite time at which the literal 40-working-state machine reaches YES on the fresh tape with unary denominator $2^A$ and the single row $(2,B)$. Both parities are allowed. The quantifiers are $\forall q,n\,\exists T$, with a new input for each pair.

We will prove

$$
 \begin{aligned}
 \mathrm{Dirichlet\ GRH}&\Longrightarrow\mathrm{Poisson\ identities}
 \Longrightarrow\mathrm{real\ samples}\\
 &\Longrightarrow\mathrm{GridFormula}
 \Longrightarrow A\le B\Longrightarrow\mathrm{M40.AllYes}.
 \end{aligned}
$$

Here **RR** means the two-real-variable identity in [AHVR.PoissonIdentity](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/project/src/AHVRAssembly.lean#L19), with the [primitive completion](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/project/src/AHVRCharacter.lean#L18) and the [WA03 interpretation](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/The_end_of_rh/B-Tier.txt#L261-L281). Only the scalar identity is needed. The all-scale additive KGRH criterion is a different claim. This proof uses neither additive KGRH nor a comparison between machines.

## 2. From GRH to one spectrum at every height and width

For a primitive character $\eta$ of conductor $f$ and parity $\epsilon\in\{0,1\}$, use
$$
 \Xi_\eta(s)=
 [s(s-1)]^{\mathbf 1_{f=1}}
 (f/\pi)^{(s+\epsilon)/2}\Gamma((s+\epsilon)/2)L(s,\eta).
$$
A nonzero factor independent of $s$ has no effect. In particular the conductor-one branch is a constant multiple of Riemann's entire $\xi$.

We use the classical unconditional facts about these completions. They are entire of order at most one. Their zeros are precisely the nontrivial zeros with multiplicity, and the functional equation and conjugation give
$H(z)=\omega\overline{H(-\bar z)}$ for $H(z)=\Xi_\eta(1/2+z)$ and $|\omega|=1$. The unconditional nonvanishing on $\Re s=1$, the functional equation and removal of the conductor-one poles take care of the strip boundaries. See [Helfgott, Part I, §§3.5.5 and 3.7.3–4](https://webusers.imj-prg.fr/~harald.helfgott/anglais/PartI.pdf#page=58). The primitive cases are included in the hypothesis for all moduli. GRH is used here to place every zero of $H$ on the imaginary axis.

Write its central multiplicity as $m$ and the other zeros as $i\gamma$, repeating each occurrence. The centered genus-one factorization is
$$
 H(z)=z^m e^{c+bz}\prod_{\gamma\ne0}
       \left(1-\frac z{i\gamma}\right)\exp\left(\frac z{i\gamma}\right),
 \qquad \sum_{\gamma\ne0}\gamma^{-2}<\infty .
$$
Each noncentral factor is invariant under reflection followed by conjugation. The central factor contributes only a sign. Comparing the logarithmic derivatives of the remaining exponentials gives $b=-\bar b$. In each logarithmic derivative of a noncentral factor the correcting constant $1/(i\gamma)$ is also purely imaginary. Thus for **the same ordinates** and every $\tau\in\mathbb R$, $a>0$,
$$
 \Re\frac{\Xi'_\eta}{\Xi_\eta}(1/2+a+i\tau)
 =\sum_\gamma\frac{a}{a^2+(\tau-\gamma)^2}. \tag{1}
$$
The sum includes $m$ copies of zero. It converges absolutely by the displayed inverse-square bound. This argument works for each complex character separately. It does not require the ordinates of a single character to come in opposite pairs.

## 3. The countable certificate actually used

Fix $q\ge2$, put $d=\varphi(q)$, and sum over all $d$ characters $\chi\bmod q$ using their primitive inducers $\chi^*$ of conductors $f_\chi$. **The character sums below are totals, with no division by $d$.** Write $e,o$ for the even and odd counts. At $q=2$ these are $1,0$. For $q>2$ they are $d/2,d/2$ by orthogonality at $-1$. There is one conductor-one summand. Define
$$
 D=\sum_\chi\log f_\chi,\quad C=\frac{D-d(\log\pi+\gamma_E)}2,
 \quad F(s)=-\sum_\chi\Re\frac{L'}{L}(s,\chi^*)\quad(s>1),
$$
where $\gamma_E$ is Euler's constant. With $\psi=\Gamma'/\Gamma$, put
$$
 H_q(s)=\frac1s+\frac1{s-1}+\frac{D-d\log\pi}{2}
    +\frac e2\psi(s/2)+\frac o2\psi((s+1)/2).
$$

**Real sample condition.** There is one multiset of real ordinates $(t_i)_i$ for this $q$ such that, for every integer $s\ge2$,
$$
 P(s):=\sum_i p_s(t_i)=H_q(s)-F(s),\qquad
 p_s(t)=\frac{s-1/2}{(s-1/2)^2+t^2}. \tag{2}
$$
The sums must converge. Equation (1) gives (2) by disjoint union over $\chi$, taking $\tau=0$, $a=s-1/2$. This proves the sample condition under GRH. In the rest of the proof the ordinates can be any witnesses of (2). Their identification with actual zeros is no longer needed.

The total at $s=2$ fixes
$$
 \begin{aligned}
 W&=2P(2)=\sum_i\frac3{9/4+t_i^2}=3+D-d\,g_q-2F(2),\\
 g_q&=\log\pi+\gamma_E+\frac{2o}{d}(\log2-1).
 \end{aligned} \tag{3}
$$
Indeed $\psi(1)=-\gamma_E$ and $\psi(3/2)=2-\gamma_E-2\log2$. Define $u=P(1)$ **from the ordinates**. There is no evaluation of the singular Euler expression at 1. Term by term $0\le p_1(t)\le(3/2)\,2p_2(t)$, so $0\le u\le3W/2$. In particular the only arithmetic samples required are $2,3,\ldots$.

The original certificate has a continuum of test points. Its restriction here consists of countably many scalar identities on one common spectrum. A single bound at $2$ controls size but does not determine the prime sum. The remaining samples do that work.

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
In fact the integral of $(y-m)_+$ against this weight is $m^{-s}/[s(s+1)]$. Absolute convergence follows from $\Lambda(m)\le\log m$ and the [Dirichlet Euler product](https://dlmf.nist.gov/25.15#E2).

### 4.1. The elementary terms

Write $b_j=e$ for even $j$ and $b_j=o$ for odd $j$. Set
$$
 c_0=-1+C-o\log2,\qquad c_{-1}=-\frac32+C+e(1-\log2).
$$
These are the finite parts of $H_q$ at $0,-1$. To check them, the pole of $\psi(z)$ at zero is $-1/z$, its finite part there is $-\gamma_E$, and
$\psi(1/2)=-\gamma_E-2\log2$, $\psi(-1/2)=\psi(1/2)+2$.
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

Here is a direct check of its transform. The [digamma expansion](https://dlmf.nist.gov/5.7#E6) gives
$$
 H_q(s)=\frac1s+\frac1{s-1}+C+
 \sum_{r\ge0}\left(\frac d{2r+2}-\frac e{s+2r}-\frac o{s+2r+1}\right).
$$
Truncate in complete $r$-blocks and divide by $s(s+1)$. The truncated rational function tends to zero at infinity. Its partial fractions at $1,0,-1$ are
$$
 \frac{1}{2(s-1)},\qquad
 \frac{1-e}{s^2}+\frac{c_0-(1-e)}s,\qquad
 \frac{o}{(s+1)^2}+\frac{o-c_{-1}}{s+1},
$$
using the finite parts of the truncation in this calculation. Each further pole $-j$, $j\ge2$, gives $-b_j/[j(j-1)(s+j)]$. The paired summands are locally $O_q((1+|s|)/r^2)$ away from the poles, so the finite parts converge after removing the specified principal parts. The tail fractions converge absolutely. Since
$\mathcal T_s(y^{v+1})=1/(s-v)$ and $\mathcal T_s(y^{v+1}\log y)=1/(s-v)^2$ for $v=1,0,-1,-2,\ldots$, this proves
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

Define $f(0)=0$ and for $0<x\le1$ let
$$
 f(x)=x^3\big[y^2/2+R(y)-S(y)\big],\qquad y=1/x.
$$
This is continuous. Each new summand of $S$ enters with value zero, $S(y)=O_q(y^2\log(2y))$, and $R(y)=O_q(y\log(2y))$. Changing variables gives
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

First $F(2)\ge0$. For $p\nmid q$ the sum of $\Re\chi^*(p^k)$ is $d$ times the indicator of $p^k\equiv1\bmod q$. For $p^v\Vert q$, write $q=p^v m$. Only characters trivial on the $p^v$ component have a nonzero primitive value there. They are in bijection with characters modulo $m$, so the sum is $\varphi(m)$ times the indicator of $p^k\equiv1\bmod m$. These nonnegative coefficients prove the assertion. At $q=2$ the ten terms of $-\zeta'/\zeta(2)$ with indices $2,3,4,5,7,8,9,11,13,16$ already sum to more than $0.50486$.

The principal conductor is one, hence $D\le(d-1)\log q$. Also $\log\pi+\gamma_E\ge1.721$. For example, $H_{16}^{\rm harm}-\log16-1/32\ge0.5768$ is a lower bound for $\gamma_E$, since $H_m^{\rm harm}-\log m-1/(2m)$ increases to $\gamma_E$ by the trapezoid inequality for $1/x$. Use $\pi>3.1415$ to get $\log\pi>1.1445$. Consequently $g_q\ge1.414$ when $q>2$. Equation (3) now gives
$$
 0\le W\le d\,Z_q,\qquad
 Z_q=\begin{cases}
 0.30 & q=2,\\
 \log q-1.414+(3-\log q)/d & q>2.
 \end{cases} \tag{10}
$$
In the exceptional case the upper bound before rounding is $3-1.721-1=0.279$.

Here is a shortcut for the finite parts. Put $J=3+D-dg_q$. From (3) we have $0\le W\le J\le3+d\log q$. The identity $J=3+2C+2o(1-\log2)$ gives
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
At $y=qt+1$ this is exactly [GridFormula](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/RHRed/GIGAGP/M149Proof/ForwardExtra.lean#L80). It was derived using only (2) as the spectral assumption. In particular neither an assumed equality between a witness list and actual zeros nor an assumed remainder estimate is needed for this implication.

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

**This proves the stated conditional implication on paper.** Generating $q,n,A,B$ and writing the tapes is external. The theorem concerns fresh inputs only and requires no M149 machine theorem.

## 9. Lean boundary and reproducibility

See the [machine results on Leaner](../LEANER_MACHINE_RESULTS.md) for the full build history.

* [Moments.lean](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Moments.lean) proves uniqueness for continuous real profiles from all natural moments. [Resolvent.lean](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Resolvent.lean) proves the partial fractions, uniform control, continuity and summed moment identity in §4.2. [Leaner 1](https://github.com/randogelist/test/actions/runs/51412023058/job/158858522688) passed at **35cc1d4f4ae841b322d6daa99b43bb48c48d075b**. The two printed results use only propext, Classical.choice and Quot.sound.
* [Direct.lean](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/weakpnt/RHRedWeakPNT/M40/Direct.lean) supplies the path from the grid estimate and finite comparisons to M40.AllYes. The [earlier Leaner 1 run](https://github.com/randogelist/test/actions/runs/51407794373/job/158843829902) checked that route at **f80266a755d94ada7b0b513579903e967b084739**. The older end theorem takes two additional analytic premises. Its built-in finite check uses native evaluation.
* The GRH-to-completion argument, the translation from the real arithmetic samples to the moments of the specific prime profile, and the assembly of these estimates into GridFormula remain paper steps for the new route. This document does not report a Lean proof from GRH alone, a database admission or a proof of GRH.
* Execute **python rr-margins.py** and **node ../m149/check-weights.cjs** from this folder to reproduce the rational and integer checks. The analytic calculation adapts the project's [integrated formula](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/m149/forward/forward.md#L57) to total sums, a countable sample condition and the existing [grid constants](https://github.com/randogelist/attack-on-stokes/blob/35cc1d4f4ae841b322d6daa99b43bb48c48d075b/rh-red/RHRed/GIGAGP/M149Proof/Forward.lean#L37-L47).
