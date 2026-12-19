# Density one in derivative order at a fixed odd zeta argument

**OZDI_FIXED_ODD_DERIVATIVE_DENSITY** · 19 December 2026

[B-Tier register](OZDI_FIXED_ODD_DERIVATIVE_DENSITY_B-TIER.txt) · [Elementary Lean source](../OZDI_asym/OZDI_asym/FixedOdd.lean) · [Sharp Lean source](../OZDI_asym/OZDI_asym/FixedOddSharp.lean)

The elementary Lean theorem covers equations (1a) and (1b) at $s=3$. The second Lean theorem in §2.4 raises the height to $n/2-1$ and shows that every linear height slope above $1/2$ fails for the same margin. The full argument for arbitrary fixed blocks appears in §§3–6.

## 1. Statement

Fix $s=2k+3$, with $k\ge0$ fixed for the entire argument. In particular take $s=3$. Put
$$
 a=s-1,\qquad A_n=\frac{n!}{a^{n+1}},\qquad
 Z_{n,J}=(\zeta^{(n)}(s),\zeta^{(n+1)}(s),\ldots,\zeta^{(n+J)}(s)).
$$
The variable is the **order of differentiation**. All entries use the same numerical argument. Write $H(P)$ for the maximum absolute coefficient in the ordinary monomial basis.

**A. Two consecutive orders, elementary.** For every sufficiently large integer $n$, every nonconstant integer polynomial in two variables satisfying
$$
 \deg P\le n-\left\lceil\frac{2n}{\log n}\right\rceil,\qquad
 H(P)\le\frac{n}{2a}
$$
obeys
$$
 \boxed{|P(\zeta^{(n)}(s),\zeta^{(n+1)}(s))|>A_n/n.} \tag{1}
$$
Thus the tests at $\zeta(3)$ allow height $n/4$ and degree $(1-o(1))n$ at **every sufficiently large order**. This part is independent of the later saddle calculation.

**B. Any fixed block of consecutive orders.** For each fixed $s,J,D$, $D\ge1$, there exist $\varepsilon,\delta>0$ such that
$$
 \boxed{\quad
 \#\left\{3\le n\le N:
 \begin{array}{l}
 \exists\,P\in\mathbb Z[X_0,\ldots,X_J],\quad 1\le\deg P\le D,\\
 H(P)\le n^\varepsilon,\quad |P(Z_{n,J})|\le A_n/n
 \end{array}\right\}
 \ll_{s,J,D} N^{1-\delta}.\quad} \tag{2}
$$
At a good order, all the polynomials in the box pass simultaneously. A polynomial may be selected after seeing the order. The exponents in this proof depend on a finite formal expansion and are not given numerically. A rational test may be cleared to a primitive integral polynomial before imposing the height restriction.

**C. Fixed complex polynomials.** For any fixed nonconstant complex polynomial $P$, the failure set for the margin $A_n/n$ has upper Banach density zero. More precisely, for $L\ge2$,
$$
 \sup_{u\ge0}
 \#\{n\in\mathbb N:n\ge3,\ u<n\le u+L,\ |P(Z_{n,J})|\le A_n/n\}
 \ll_{s,J,P}1+\frac{L}{\log(2+L)}. \tag{3}
$$
The natural-density estimate for a fixed complex polynomial can also be taken with a power saving by the proof of (2). Nonzero constants have no zeros and are excluded from the growing absolute margin.

In particular the sequences $n\mapsto\zeta^{(n+j)}(s)$, $j\ge0$, are algebraically independent over the constant field $\mathbb C$ modulo equality outside a density-zero set. This statement concerns the sequences. It supplies no assertion that a particular numerical tuple is algebraically independent over $\mathbb Q$.

**Evidence.** The [existing native theorem](https://github.com/randogelist/attack-on-stokes/blob/39a65fc95e4c8e789523421be5ec49aebe694d61/OZDI_asym/OZDI_asym/Density.lean) and [earlier growing tests](OZDI_Density_One.md) move the argument of zeta. The [elementary source](https://github.com/randogelist/attack-on-stokes/blob/4d812530c5c4779b1801365134097b13283efbdc/OZDI_asym/OZDI_asym/FixedOdd.lean) passed its [native work check](https://github.com/randogelist/test/actions/runs/50437360023/job/155625178928) on worker 1. This covers (1a) and (1b). The proofs use no RH, automorphic GRH, Ball–Rivoal, or numerical independence assumption.

## 2. Elementary proof for two derivatives

Remove the alternating sign by writing
$$
 X_n=(-1)^n\zeta^{(n)}(s)=\sum_{m\ge1}\frac{(\log m)^n}{m^s}.
$$
Replacing the variables by their signed versions preserves total degree and coefficient height. For complex tests it suffices to handle the two possible sign choices separately.

The integral of $f(t)=t^{-s}(\log t)^n$ from 1 to infinity is $A_n$. The absolute difference between the sum and the integral is at most the total variation of $f$, which is twice its maximum $(n/(es))^n$. Consequently
$$
 X_n=A_n(1+O_s((a/s)^n)),\qquad
 r_n:=X_{n+1}/X_n=\frac{n+1}{a}(1+O_s((a/s)^n)).
$$
Here Stirling's formula, or the bound $n!\ge(n/e)^n$, suffices.

The monomials of degree $d$ have positive values $X_n^d r_n^j$, $0\le j\le d$. Consecutive values within a degree have ratio $r_n$. The gap to the next degree has ratio $X_n/r_n^d$. At $D_n=n-\lceil2n/\log n\rceil$,
$$
 \log X_n-D_n\log r_n=n+o(n).
$$
Hence every successive ratio in the ordered list up through degree $D_n$ is at least $r_n$. For a nonconstant integer polynomial let $V$ be the largest active monomial value. Its coefficient has magnitude at least one, and all smaller terms together have magnitude at most $V H(P)/(r_n-1)$. This is at most $2V/3$ eventually. Since $V\ge X_n\sim A_n$, (1) follows.

**An explicit starting point at $s=3$.** For $n\ge20$ the relative error in $X_n/A_n$ is at most $4(2/3)^n<1/100$, by the same variation bound. Consequently
$$
 \frac{99(n+1)}{202}\le r_n\le \frac{101(n+1)}{198}<n,\qquad
 r_n-1\ge\frac{9n}{20}.
$$
Also
$$
 \log(X_n/n^{D_n})\ge(1-\log 2)n+\log(0.99/2)>0 .
$$
Thus the ratio of successive monomials is at least $r_n$. The tail relative to the leading monomial is bounded by $(n/4)/(9n/20)=5/9$. We get the explicit improvement
$$
 \boxed{\quad n\ge20,\quad 1\le\deg P\le D_n,\quad H(P)\le n/4
 \quad\Longrightarrow\quad
 |P(\zeta^{(n)}(3),\zeta^{(n+1)}(3))|>\frac25\,\frac{n!}{2^{n+1}}.\quad} \tag{1a}
$$
At $n=100$ the degree and height limits are $56$ and $25$.

### 2.1. Integral comparison used in the elementary Lean theorem

For $s=3$ write $K_{n,k}(t)=(\log t)^n/t^{k+1}$. On $1\le m\le t\le m+1$ one has
$$
 K_{n,2}(t)-16K_{n,3}(t)\le K_{n,2}(m+1),
 \qquad
 K_{n,2}(m)\le K_{n,2}(t)+16K_{n,3}(t).
$$
Indeed, for $x\ge1$,
$$
 x^4+16x^3-(x+1)^4=(x-1)(11x^2+5x+1)+x^3\ge0 .
$$
Apply this at $x=m$ to obtain $t^4\le(t+16)m^3$. At $x=t$ it gives
$t(m+1)^3\le(m+1)^4\le(t+1)^4\le t^4+16(m+1)^3$.
The two bounds follow by the monotonicity of $(\log t)^n$ on this interval.

Integrate each cell and sum over integers $m=1,\ldots,N$. The right endpoints give the sum through $N+1$ since $K_{n,2}(1)=0$ for $n>0$. The left endpoints give the sum through $N$. Let $N$ tend to infinity and substitute $u=k\log t$ in each integral. For $k>0$ the integral is $n!/k^{n+1}$, so
$$
 |X_n-A_n|\le 16\,\frac{n!}{3^{n+1}},
 \qquad
 16(2/3)^{n+1}\le 16(2/3)^{21}<1/100\qquad(n\ge20).
$$
This supplies the very same $99/100$ and $101/100$ bounds used above. For the degree estimate set $b=\lceil2n/\log n\rceil$. For $n\ge20$, $b\le n$, $n^b\ge e^{2n}$ and $2^{n+2}\le e^n$. The single term $n^n/n!\le e^n$ of the exponential series yields
$$
 n^{D_n}2^{n+2}\le n^{D_n}e^n\le n!\,,\qquad
 r_n^{D_n}\le n^{D_n}\le A_n/2\le X_n .
$$

For a complex pair $(u_0,u_1)$ let $X=|u_0|$ and $r=|u_1|/X$. If $X>0$, $r>1$ and $r^D\le X$, monomial norms
$X^{d_0+d_1} r^{d_1}$ for $d_0+d_1\le D$ are separated by a factor at least $r$. To see this across two different total degrees, the lower one is at most $D-1$, so $r^{d_1+1}\le X$. Within a degree, the exponents $d_1$ suffice. With height $H$ and $9H\le5(r-1)$, removing the largest active monomial of weight $V$ leaves a sum of norm at most $5V/9$. The same bound follows by induction on a finite set with all weights $\le V/r$. Removing its largest weight $W$, one obtains $HW+5W/9\le 5rW/9\le5V/9$. The leading coefficient has absolute value at least one, so the reverse triangle inequality gives $4V/9\ge4X/9$. At our pair this is at least $11A_n/25>2A_n/5$. This proof treats both signs of the derivatives at once.

### 2.2. Uniform density on positive orders

Let $F(u,L)$ count the positive orders $u<n\le u+L$ where **some** admissible polynomial fails the strict margin in (1a). For natural $u,L$ all failures lie in $\{1,\ldots,19\}$. In particular
$$
 F(u,L)\le19,\qquad
 \lim_{L\to\infty}\sup_{u\ge0}\frac{F(u,L)}{L}=0.                    \tag{1b}
$$
This counts an order only once even if multiple tests fail there. The bound 19 is an upper bound and does not assert that any order actually fails.

### 2.3. Effective tail for a fixed complex polynomial in the pair

Let $P\in\mathbb C[X,Y]$ be nonconstant, $d=\deg P$, and let $j$ be the largest exponent of $Y$ among its monomials of degree $d$. Write $c=[X^{d-j}Y^j]P\ne0$, $H=\max|\operatorname{coeff} P|$ and
$$
 N_P=\max\{64,\ 2d,\ \lceil 4H/|c|\rceil\}.
$$
For **every** $n\ge N_P$,
$$
 |P(\zeta^{(n)}(3),\zeta^{(n+1)}(3))|
 \ge \tfrac49 |c| X_n^d r_n^j
 \ge \tfrac{11}{25}|c|A_n.                                      \tag{1c}
$$
Indeed, $\log n\ge4$ implies $D_n\ge\lfloor n/2\rfloor\ge d$. The weight ordering in §2.1 gives $V=X_n^d r_n^j$ for the largest active weight. The sum of the remaining terms has norm at most
$HV/(r_n-1)\le 5|c|V/9$. Only the leading coefficient needs a lower bound. Now $V\ge X_n\ge 99A_n/100$, which proves (1c). Nonzero constants have no zeros.

The same estimate identifies the leading term including its phase. Write $u_n=\zeta^{(n)}(3)$ and $v_n=\zeta^{(n+1)}(3)$. For $n\ge20$ and $1\le d\le D_n$ the leading term has modulus $|c|V>0$. Hence
$$
 \left|\frac{P(u_n,v_n)}{c u_n^{d-j}v_n^j}-1\right|
 \le \frac{H}{|c|(r_n-1)}
 \le \frac{20H}{9n|c|}.                                             \tag{1d}
$$
This relative estimate also applies when the polynomial depends on $n$. The quotient tends to one along any such family with $H/|c|=o(n)$ and $1\le d\le D_n$. The proof divides the absolute tail estimate by the norm of the leading term, without a lower bound on the other nonzero coefficients.

In particular the two derivative sequences are algebraically independent over $\mathbb C$ modulo eventual equality on **every infinite subset of orders**. Indeed, any nonzero polynomial has only finitely many zero evaluations on the full sequence. This also supplies an effective cutoff for the margin $A_n/n$ by additionally requiring $n>25/(11|c|)$. The integer-coefficient Lean theorem covers (1a)–(1b). Formulas (1c) and (1d) are paper consequences of the weight estimates and the leading-coefficient argument.

### 2.4. Near-optimal integer height for the explicit margin

The elementary weight comparison also gives
$$
 \boxed{\quad n\ge20,\quad 1\le\deg P\le D_n,\quad H(P)\le n/2-1
 \ \Longrightarrow\ |P(u_n,v_n)|>2A_n/5,\quad P\in\mathbb Z[X,Y].\quad} \tag{1e}
$$
The [sharp Lean source](https://github.com/randogelist/attack-on-stokes/blob/09dd0ae70ceaf7d5e6f1ac29df4fd913ffbb3b78/OZDI_asym/OZDI_asym/FixedOddSharp.lean) passed a [native work check](https://github.com/randogelist/test/actions/runs/50438731787/job/155629658739) on worker 1. The endpoint `Secondgen.Admission.OZDI_FIXED_ODD_DERIVATIVE_DENSITY_SHARP` covers (1e), the same uniform window limit as in (1b), the explicit odd-order obstruction, both strict slope implications and the least upper bound.

Set $e_n=16(2/3)^{n+1}$. Section 2.1 gives $|X_n/A_n-1|\le e_n$. Here $e_{20}<1/300$ and $(n+1)e_n$ decreases for $n\ge20$. Thus
$$
 \left|r_n-\frac{n+1}{2}\right|
 \le\frac{n+1}{2}\,\frac{e_n+e_{n+1}}{1-e_n}
 <\frac{35}{598}<\frac1{16}.
$$
Hence $r_n-1-H(P)\ge7/16$. If the largest active weight $V$ is at least $r_n X_n$, the geometric estimate gives
$$
 |P(u_n,v_n)|\ge\frac{r_n-1-H(P)}{r_n-1}V
 \ge \frac7{16}\frac{r_n}{r_n-1}X_n>\frac25 A_n.
$$
The only other possibility is $V=X_n$, by the ordered list in §2.1. Then $P$ has the form $bX+c$ with $|b|\ge1$, so $|P(u_n,v_n)|\ge X_n-H(P)$. Since $1\le D_n$ and $n^{D_n}\le A_n/2$, we have $n/2\le A_n/4$, which proves the desired margin also in this case.

For every odd $n\ge21$ the linear polynomial
$$
 P_n(X,Y)=Y+\frac{n+1}{2}X
$$
has integer coefficients, degree one and height $(n+1)/2$. It is in the degree range since $\log n\ge\log 20>5/2$ implies $D_n\ge1$. The alternating signs give
$$
 |P_n(u_n,v_n)|=X_n\left|r_n-\frac{n+1}{2}\right|
 < X_n/16<2A_n/5 .
$$
The additional estimate on paper gives $|P_n(u_n,v_n)|=O(n e_n A_n)=o(A_n/n)$. Thus $1/2$ is the supremum of constants $\lambda$ for which the margin in (1a) holds eventually at all heights $H\le\lambda n$ with the same degree cap. Every $\lambda<1/2$ follows from (1e) and every $\lambda>1/2$ fails along the odd orders. The boundary $\lambda=1/2$ is left undecided. The example establishes a small value, without asserting a zero.

### 2.5. Why larger blocks need an additional argument

For three orders a new phenomenon occurs. The pole values $A_n,A_{n+1},A_{n+2}$ satisfy
$$
 a A_n A_{n+2}-a A_{n+1}^2-A_n A_{n+1}=0 .
$$
A relative approximation by the pole alone cannot decide this quadratic test on the actual derivatives. We next analyze the remainder.

## 3. A complex saddle for the remainder

Let $E_n=X_n-A_n$. For $n\ge3$ Poisson summation on the function equal to $t^{-s}(\log t)^n$ for $t\ge1$ and zero otherwise gives
$$
 E_{n+j}=2\Re \sum_{m\ge1}
 \int_0^\infty u^{n+j} e^{-au+2\pi i m e^u}\,du. \tag{4}
$$
The extension has two integrable derivatives and vanishing boundary terms at 1. The periodized function converges uniformly and the Fourier coefficients are absolutely summable by integration by parts. The zero Fourier term is the integral already subtracted.

For large real $n$ use the solution
$$
 w e^w=\frac{in}{2\pi},\quad w=x+iy,\quad 0<y<\pi/2,\qquad
 T=n/w,\quad z=1/w .
$$
Indeed $x=y\tan y$ and $2\pi e^x |w|=n$ determine it uniquely. Then $x\sim\log n$, $y\to\pi/2$, and $|T|\sim n/\log n$. Define
$$
 B_n=\left(\frac{2\pi}{T(1+z)}\right)^{1/2}
             \exp(n\log w-T-aw),\qquad \phi(n)=\arg B_n,
$$
using continuous logarithms near the positive real axis and an unwrapped phase. We have
$$
 \log |B_n|=n\log\log n+o(n),\qquad
 \log A_n=n\log n+O_s(n). \tag{5}
$$
For real $n$,
$$
 w'=\frac{w}{n(1+w)},\quad
 \phi'=\arg w+O_s(1/n)\sim\frac{\pi}{2\log n},\qquad
 \phi''=-\frac{y}{n|1+w|^2}+O_s(n^{-2}). \tag{6}
$$
For the phase derivative use $(n\log w-n/w)'=\log w$. The other log derivatives come from $-aw$ and the square root, with derivatives $O_s(1/n)$ and second derivatives $O_s(1/n^2)$.

### 3.1. Remainder estimates for the contours

In the term with index $m$ shift the $u$-path to the vertical segment from $0$ to $iy$ followed by $u=v+iy$, $v\ge0$. This is valid for each term by a rectangle and the decay $e^{-av}$ on the right edge. The vertical segments, summed absolutely after the shift, cost at most
$$
 \int_0^y\frac{t^{n+j}}{e^{2\pi\sin t}-1}\,dt=O_j((\pi/2)^n).
$$
On the horizontal path the real part of the exponent for the first mode, omitting the fixed amplitude, is
$$
 F(v)=n\log|v+iy|-2\pi e^v\sin y .
$$
It satisfies $F'(x)=0$, is strictly concave for $v>y$, and $-F''(v)\asymp n/x$ on $|v-x|\le1$. Outside a fixed small neighborhood $|v-x|\le c_0$ it loses at least $c n/x$ for $v>y$, by concavity. The piece $0\le v\le y$ is $O(C^n)$ before normalization. The sum of the higher horizontal modes is bounded by the first absolute integrand times
$$
 \frac{e^{-2\pi e^v\sin y}}{1-e^{-2\pi e^v\sin y}}.
$$
This is bounded everywhere and exponentially small in $n/x$ on the central neighborhood. Integrating the remaining factor $e^{-av}|v+iy|^j$ gives a bounded integral. All discarded contributions are therefore smaller than $|B_n|\,|T|^{-K}$ for every fixed $K$, since the normalization costs only polynomial factors in $n$.

### 3.2. The full expansion, at any fixed truncation order

Put $u=w+t$. The exponent after removing its value at the saddle is
$$
 T\left(\frac{\log(1+zt)}z-e^t+1\right)
 =T\left(-\tfrac12(1+z)t^2+R_z(t)\right),\qquad R_z(t)=O(t^3).
$$
All local series here have removable values at $z=0$. Define formal series
$$
 V_p(T,z)=\sum_{\ell\ge0}V_{p,\ell}(z)T^{-\ell},
$$
where
$$
 V_{p,\ell}(z)=
 \sum_{m=0}^{2\ell}
 \frac{(2(\ell+m)-1)!!}{m!(1+z)^{\ell+m}}
 [t^{2(\ell+m)}]\left(t^p e^{-at}R_z(t)^m\right),\qquad (-1)!!=1.
 \tag{7}
$$
These are rational functions over $\mathbb Q$ regular at $z=0$, since $a$ is an integer. In particular $V_{0,0}=1$. With the notation $[V_p]_{\le K}$ for truncation through $T^{-K}$, (4) gives
$$
 E_{n+j}=2\Re\left\{B_n\sum_{p=0}^j {j\choose p}
                       w^{j-p}[V_p(T,1/w)]_{\le K}\right\}
    +O_{s,j,K}(|B_n|\,x^j |T|^{-K-1}).                         \tag{8}
$$

To justify the expansion, take a small fixed symmetric real interval in $t$. We have $\Re(T(1+z))\gg |T|$, and $|T R_z(t)|$ is absorbed by half the Gaussian decay for sufficiently small interval radius. Expand $\exp(T R_z(t))$ through $m=2K+1$. The integrated remainder after Gaussian normalization is bounded by a constant times
$$
 |T|^{1/2+2K+2}\int_{\mathbb R}|t|^{6K+6}e^{-c|T|t^2}\,dt
 =O(|T|^{-K-1}).
$$
For each $m$ expand the remaining amplitude through order $2(K+m)+1$ in $t$, at the same normalized error. Extend polynomial Gaussian integrals to the real line with exponentially small error. Odd powers integrate to zero, and even powers give (7). The cubic vanishing of $R_z$ forces $m\le2\ell$ for a term of order $T^{-\ell}$. These bounds are uniform for the finitely many $p,j$ being used.

## 4. Why polynomial cancellation cannot persist to all orders

This is the key step for large blocks. Keeping only the first Gaussian term would leave algebraic relations among the leading approximations.

### 4.1. Formal independence at $z=0$

Work in the formal Laurent series field $\mathbb C((T^{-1}))$, where $T\mapsto T+1$ acts by re-expansion at infinity. We claim that the formal Laurent series
$$
 V_1(T,0)/V_0(T,0),\ldots,V_J(T,0)/V_0(T,0)
 \quad\text{are algebraically independent over }\mathbb C(T). \tag{9}
$$
For $J=0$ the assertion is empty. At $z=0$ consider, for real $T$ large and bounded complex $\xi$,
$$
 \begin{aligned}
 F(T,\xi)
 &=\sqrt{\frac{T}{2\pi}}\int_{\mathbb R}
      e^{(\xi-a)t+T(t-e^t+1)}\,dt\\
 &=\sqrt{\frac{T}{2\pi}}e^T T^{-(T-a+\xi)}\Gamma(T-a+\xi).
 \end{aligned}
$$
Substitution $v=T e^t$ proves the equality. The same expansion as in §3.2 is uniform for $\xi$ in bounded disks. The tails are exponentially small since $t-e^t+1$ has a strict maximum at zero, decreases at least linearly towards $-\infty$ in the left tail, and decreases exponentially in the right tail. Cauchy's formula permits differentiation in $\xi$. Thus $V_p(T,0)$ is the full formal expansion of $\partial_\xi^p F(T,0)$.

Let $f(T)$ denote the formal expansion of $\partial_\xi\log F(T,0)$, and put $U(T)=f'(T)+1/T$. At the level of actual functions, writing $\psi=\Gamma'/\Gamma$, the log derivative is $\psi(T-a+\xi)-\log T$. Hence its expansion is
$$
 f(T+\xi)+\log(1+\xi/T).
$$
For real bounded $\xi$ this follows by translation of the one-variable asymptotic series. Each coefficient is a polynomial in $\xi$, so the formula gives the same coefficients as the locally uniform complex expansion. This justifies the formal derivatives without differentiating an uncontrolled error. The gamma recurrence now gives
$$
 f(T+1)-f(T)=\frac{1}{T-a}-\log(1+1/T),\qquad
 U(T+1)-U(T)=-\frac{1}{(T-a)^2}.                                  \tag{10}
$$

**Difference argument.** The series $U,U',\ldots$ are algebraically independent over $\mathbb C(T)$. Otherwise take a finite list through order $k$ with a dependence and choose a relation $P(T,Y)$ with least leading monomial for a graded lexicographic order, normalized to leading coefficient one. By (10), for
$$
 r_j(T)=\frac{(-1)^{j+1}(j+1)!}{(T-a)^{j+2}},\qquad 0\le j\le k,
$$
the difference $P(T+1,Y+r(T))-P(T,Y)$ is another relation with strictly smaller leading monomial if nonzero. Thus it vanishes identically as a polynomial. The top homogeneous part $P_d$ has rational-function coefficients invariant under $T\mapsto T+1$, hence constant. Comparing degree $d-1$ gives
$$
 P_{d-1}(T+1,Y)-P_{d-1}(T,Y)=-\sum_j r_j(T)\,\partial_j P_d(Y).
$$
At least one coefficient on the right is a nonzero constant combination of the $r_j$, since $d>0$ and their pole orders are distinct. Such a function has exactly one pole, at $a$. A rational difference $R(T+1)-R(T)$ cannot have this property. In the orbit $a+\mathbb Z$ any nonempty finite set of poles of $R$ produces two uncancelled outer poles in the difference. With no poles in that orbit the difference has none there. This is the contradiction.

If $f$ satisfied an algebraic differential equation over $\mathbb C(T)$, take the least $k$ for which $f^{(k)}$ is algebraic over the field of the preceding derivatives. Differentiating its separable minimal equation shows the field through order $k$ is closed under differentiation. It would contain every derivative of $U=f'+1/T$ and have finite transcendence degree, a contradiction. Thus $f,U,U',\ldots$ are algebraically independent, by the invertible triangular change from $f,f',f'',\ldots$.

The derivatives of $\log F$ with respect to $\xi$ at $\xi=0$ have formal expansions $f,U,U',\ldots$. Each normalized ordinary derivative $F^{(p)}_\xi/F$ is the $p$th log derivative plus a polynomial in lower log derivatives, by the product rule. This second triangular change proves (9).

### 4.2. Transfer to the actual complex saddle

Let $Q(n,Y_0,\ldots,Y_J)$ be a nonzero polynomial, homogeneous of degree $q$ in $Y$. Put
$$
 W_j=\sum_{p=0}^j{j\choose p}w^{j-p}V_p(T,1/w).
$$
Then
$$
 \boxed{Q(wT,W_0,\ldots,W_J)\ne0
           \quad\text{as a formal series over }\mathbb C(w)
                 \text{ in }T^{-1}.}                                  \tag{11}
$$
Indeed, first replace the $V_p$ by independent symbols $Y'_p$. The triangular binomial change has diagonal one, and replacing $n$ by $wT$ is injective. The resulting polynomial in $w$ has a nonzero top coefficient $Q_*(T,Y')$ homogeneous of degree $q$ in $Y'$. After the series substitution its top $w$ coefficient at infinity is $Q_*(T,V(T,0))$, coefficient by coefficient in $T^{-1}$. Regularity at $1/w=0$ justifies this extraction. Dividing by $V_0(T,0)^q$ reduces nonvanishing to (9), since dehomogenizing a nonzero homogeneous polynomial at the first variable equal to one preserves nonvanishing.

This is a formal coefficient argument with two independent symbols. In the next step $T=n/w$ and $w=w(n)$ again have their actual values.

## 5. Reduce a polynomial test to finitely many phases

Work with the positive $X_n$ first. Write $v_0(n)=1$ and $v_j(n)=a^{-j}\prod_{i=1}^j(n+i)$. Expand exactly
$$
 P(Y+A v(n))=\sum_{d,q} A^d Q_{d,q}(n,Y),
 \qquad Q_{d,q}\text{ homogeneous of degree }q\text{ in }Y.
$$
Choose the largest $d$ with some nonzero coefficient polynomial and then the largest $q$ at that $d$. Write $Q=Q_{d,q}$. For a nonconstant $P$ we have $d\ge1$. Otherwise the linear term in $A$ would give $\sum_j v_j(n)\partial_j P(Y)=0$. The $v_j$ have distinct degrees and are linearly independent over $\mathbb C$, forcing all partial derivatives to vanish.

Evaluate at $A=A_n$, $Y_j=E_{n+j}$. By (5) and (8) every lower group, divided by $A_n^d |B_n|^q$, is $O(H(P)n^{-L})$ for any fixed $L$. This follows first from $A_n/|B_n|^C$ growing faster than every power of $n$ for every fixed $C$, and then from the same property for $|B_n|$. The degrees and coefficient bounds of all $Q_{d,q}$ are controlled by $s,J,D$ and $H(P)$.

Let $E=JD$, an upper bound on the degree in $n$ of these coefficient polynomials. Expanding (8) and using $T=n/w$ gives, to any fixed order $K$,
$$
 \frac{P(X_n,\ldots,X_{n+J})}{A_n^d |B_n|^q n^E}
 =
 \sum_{\ell=0}^K n^{-\ell}
       \sum_{\nu=0}^q c_{\ell,\nu}(w,\bar w)
                  e^{i(2\nu-q)\phi(n)}
 +O\!\left(H(P)(\log n)^C n^{-K-1}\right).                            \tag{12}
$$
Every $c_{\ell,\nu}$ is a rational function of the two indicated variables, linear in the coefficients of $Q$. For integral $P$ their numerators, over fixed common denominators, have rational coefficients with a bounded common integer denominator. All degrees, the power $C$ and the coefficient denominator bounds depend only on $s,J,D,K$. This follows directly by finite expansion of (7), with rational $v_j$ and the two factors $B_n,\bar B_n$ separated out.

There is a single finite truncation order $K$ sufficient for all choices of $P$ at fixed $s,J,D$. Indeed, the frequency $+q$ comes only from choosing the positive complex saddle in all $q$ factors. Its formal expansion is the one in (11), divided by $n^E$ and rewritten in $n^{-1}$. This substitution is invertible over $\mathbb C(w)$. The map from the finite-dimensional space of possible $Q$ at each $q$ to the entire series is injective. The kernels of its successive finite truncations form a descending sequence of subspaces with zero intersection, hence are eventually zero. Take the maximum required order over $0\le q\le D$.

For each $P$, take the **least** $\ell\le K$ with some $c_{\ell,\nu}$ nonzero as a rational function. Put $c_\nu=c_{\ell,\nu}$. Then
$$
 \frac{P(X_n,\ldots,X_{n+J})}{A_n^d |B_n|^q n^{E-\ell}}
  = e^{-iq\phi(n)} \sum_{\nu=0}^q c_\nu(w,\bar w)e^{2i\nu\phi(n)}
     +O\!\left(H(P)(\log n)^C/n\right).                                \tag{13}
$$
When $q=0$, $Q$ is a polynomial in $n$ and $\ell\le E$. When $q>0$, $|B_n|$ dominates every power of $n$. In either case the normalizing denominator on the left is at least $A_n$ for large $n$, uniformly over the finitely many possible triples $(d,q,\ell)$.

### 5.1. Lower bounds for one coefficient

The substitution $(w,\bar w)=(y\tan y+iy,y\tan y-iy)$ is injective on the rational function field in two symbols. In fact $y$ and $y\tan y$ are recovered by linear combinations, and $\tan y$ is transcendental over $\mathbb C(y)$. A polynomial equation after clearing denominators would force its top coefficient to vanish at the infinitely many poles of $\tan y$. The substituted coefficients are meromorphic at $y=\pi/2$. Consequently for a fixed complex $P$, at least one $|c_\nu|$ is bounded below by a negative power of $\log n$ up to a constant for all large $n$. All coefficients have size $O_P((\log n)^C)$ and derivative in $n$ of size $O_P((\log n)^C/n)$, by (6) and meromorphicity. The corresponding upper bounds hold with a constant times $H(P)$ uniformly for the finite spaces in (12).

For varying integer polynomials we need an estimate uniform in their coefficients. In a dyadic block $R\le n<2R$, choose a nonzero $c_\nu$ in (13). Clear its fixed rational-function denominator to get a nonzero polynomial numerator in $w,\bar w$ of degree at most $L_0$. Multiplying by $(\cos y)^{L_0}$ gives a linear combination of the analytic functions
$$
 (\cos y)^{L_0-p-r}\,y^{p+r}
            \exp(i(p-r)(\pi/2-y)),\qquad p+r\le L_0 .
$$
They are linearly independent as germs by the preceding injectivity. The coefficient vector has norm bounded below by a fixed positive number because of the common integer denominator. On this block the fixed cleared denominator at $(w,\bar w)$ is bounded above by a power of $\log R$.

For completeness, in any such finite independent analytic family, derivatives through some finite order $K_0\ge1$ at $\pi/2$ give an injective map on coefficients. This follows by the same descending-kernel argument. For every unit coefficient vector, some derivative of order $j\le K_0$ has modulus bounded below there, uniformly by compactness. After a constant phase rotation its real part stays bounded below on one fixed neighborhood, using the uniform bound on the next derivative. For $j=0$ the small sublevel set is empty. For $j>0$, the real part has at most $j$ intervals of monotonicity by Rolle's theorem. Its sublevel set in absolute value at threshold $t$ is covered by at most $j$ intervals, each of length $O(t^{1/j})$, by taking $j+1$ equally spaced points and using the divided-difference mean value theorem. Thus the original modulus sublevel set is covered by $O(1)$ intervals of total length $O(t^{1/K_0})$.

Since $dy/dn=y/(n|1+w|^2)\asymp 1/(R\log^2 R)$, we conclude that, for each such $P$,
$$
 \#\{R\le n<2R: |c_\nu(w,\bar w)|<R^{-1/8}\}
 \ll R^{1-1/(9K_0)}\log^2 R+1.                                       \tag{14}
$$
Indeed $R^{-1/8}$ times the fixed polylogarithmic loss is below $R^{-1/9}$ for large $R$. Take one $K_0$ for the finitely many coefficient spaces.

## 6. Counting the exceptional derivative orders

### 6.1. Fixed polynomial, arbitrary windows

On any block of length $\lfloor c\log n\rfloor$ starting at a sufficiently large $n$, take $c>0$ small enough that the phases $2\phi$ move by less than $\pi$ throughout. By (6), the distinct nodes $e^{2i\phi}$ are separated by $\gg 1/\log n$. Freeze all the coefficients in (13) at the left endpoint. The resulting error, including the error in (13), is $O_P((\log n)^C/n)$ after increasing $C$.

At any order failing the stated margin the frozen polynomial $\sum_{\nu=0}^q c_\nu Z^\nu$ has modulus $O_P((\log n)^C/n)$ at the corresponding node. If there were $q+1$ such orders, Lagrange interpolation at these nodes would bound every coefficient by $O_P((\log n)^{C+q}/n)$. This contradicts the fixed-polynomial lower bound of §5.1. For the raw derivatives apply this argument separately to each sign choice. Thus there are $O_P(1)$ exceptional orders on each such block.

For a window of length $L$, discard orders below $\sqrt L$ at cost $O(\sqrt L)$. The rest can be partitioned into blocks of length a sufficiently small constant times $\log L$, plus an end block. All are short enough for the preceding argument even at arbitrarily late starts. This proves (3).

### 6.2. Power saving for bounded degree with increasing integer height

Fix a dyadic block $R\le n<2R$. For now take a single nonconstant integer polynomial of degree at most $D$ and height at most $(2R)^\varepsilon$, where $\varepsilon<1/32$. All constants below are uniform for these polynomials. Split the dyadic block into intervals of length $L=\lfloor R^{3/4}\rfloor$, discarding one shorter end interval. Use (14) to set aside the small-coefficient sites. On each interval having any remaining sites, freeze the coefficients in (13) at one of the remaining sites. One frozen coefficient has modulus at least $R^{-1/8}$. The drift plus truncation error and the normalized failure margin are at most
$$
 O(R^{-1/4+\varepsilon}(\log R)^C)+1/R \le R^{-3/16}
$$
for large $R$. At any remaining failure we thus have
$$
 \left|\sum_{\nu=0}^q c_\nu e^{2i\nu\phi(n)}\right|\le R^{-3/16}
$$
with frozen coefficients. For $q=0$ this is impossible. Otherwise all such nodes lie in at most $q$ arcs of length $O_D(R^{-1/(16q)})$. Indeed, if $q+1$ nodes were pairwise separated by a sufficiently large constant times $R^{-1/(16q)}$, Lagrange interpolation would make every coefficient strictly smaller than $R^{-1/8}$. A maximal separated subset gives the covering.

We record the needed distribution estimate to control these arcs, whose locations may vary from one interval to the next. Work in turns with $\theta=\phi/\pi$, so the nodes are $e^{2\pi i\theta(n)}$. By (6), $\theta''$ has fixed sign and modulus comparable to $1/(R\log^2 R)$. For $1\le h\le R^{1/4}$ the increments
$$
 \Delta(t)=h(\theta(t+1)-\theta(t))
$$
are monotone across the interval, their range has length $O(hL/(R\log^2 R))<1$, and $|\Delta'(t)|\asymp h/(R\log^2 R)$. The number of integers with increments within $R^{-1/2}$ of an integer is $O(1+\sqrt R\log^2 R/h)$. On each of the boundedly many remaining pieces the exponential sum is $O(\sqrt R)$. To verify this, write $v_n=e^{2\pi i h\theta(n)}$ and telescope
$$
 v_n=(v_{n+1}-v_n)/(e^{2\pi i\Delta(n)}-1).
$$
The reciprocal factor has size and total variation $O(\sqrt R)$ there, by monotonicity and the cotangent formula. Thus each sum is $O(\sqrt R\log^2 R)$. The Erdős–Turán discrepancy inequality with cutoff $\lfloor R^{1/4}\rfloor$ bounds the discrepancy on every such interval by $O(R^{-1/4}\log^3 R)$.

Summing the arc bounds, discarded short interval and (14), the failure count per polynomial is
$$
 O(R^{1-\kappa}\log^3 R),\qquad
 \kappa=\min\{1/(9K_0),\,1/(16D)\}>0 .
$$
For a fixed complex polynomial the same argument applies with the meromorphic lower bound instead of (14). The use of positive $X_n$ costs nothing for the simultaneous integer family because changing coordinate signs permutes it.

Put $M=\binom{J+1+D}{D}$. There are $O_{J,D}(R^{\varepsilon M})$ integer polynomials in the block under consideration. Choose $0<\varepsilon<\min(1/32,\kappa/(2M))$. The union bound and dyadic summation give (2), for example with $\delta=\kappa/3$.

### 6.3. A common density-one set for growing finite tests

One may also allow both the number of derivatives and the degree to tend to infinity at an unspecified rate. For stage $j\ge1$ use the finite family in the first $j+1$ variables with degree and integer height at most $j$. For each stage the proportion of failures tends to zero by (2). Choose strictly increasing thresholds $R_j$ so every prefix of length $N\ge R_j$ has failure proportion at most $2^{-j}$ for that stage. At $R_j\le n<R_{j+1}$ apply stage $j$. For each $j_0$ the upper density of failures from stages $j\ge j_0$ is at most $\sum_{j\ge j_0}2^{-j}$ by the prefix bounds, and the earlier stages cover only finitely many orders. Thus a single density-one set works. This argument gives no prescribed schedule for jointly growing degree and block size.

## 7. Keeping the undifferentiated value $\zeta(3)$ in the test

There is a separate arithmetic consequence of the classical bound $\mu(\zeta(3))<14$ from Apéry's approximations. A stronger published bound is given by G. Rhin and C. Viola, *The group structure for $\zeta(3)$*, Acta Arithmetica 97 (2001), 269–293. We use only the standard implication
$$
 |u+v\zeta(3)|\ge c H^{-13}\quad
 ((u,v)\in\mathbb Z^2\setminus\{(0,0)\},\ \max(|u|,|v|)\le H,\ H\ge1).
$$
Indeed, for $v\ne0$ multiply the rational-approximation lower bound with exponent 14 by $|v|$, allowing a fixed constant for small denominators. For $v=0$ use $|u|\ge1$. This quantitative input is used only in this section.

Let $A_n=n!/2^{n+1}$. For **every sufficiently large $n$**, simultaneously for every nonzero $P\in\mathbb Z[X,Y]$,
$$
 \boxed{\quad \deg_X P\le1,\quad H(P)\le A_n^{1/15}
 \quad\Longrightarrow\quad
 P(\zeta(3),\zeta^{(n)}(3))\ne0 ,
 \qquad\text{with no bound on }\deg_Y P .\quad}                       \tag{15}
$$
To prove it set $t=|\zeta^{(n)}(3)|\sim A_n$ and write $P=\sum_{j=0}^d(u_j+v_jX)Y^j$ with nonzero leading pair. Dividing by $t^d$ in absolute value, the leading term has size at least $cH^{-13}$ and the sum of all the others has size at most $(1+\zeta(3))H/(t-1)$. Their ratio is $O(H^{14}/t)=o(1)$ uniformly, proving the claim. In particular with any **fixed** coefficient bound, irrationality of $\zeta(3)$ alone suffices by taking a minimum over the finite coefficient set.

For any fixed finite block one can also include $\zeta(3)$ to degree one in a fixed rational test. If $P_0,P_1$ are rational polynomials, at least one nonzero, then $P_0+\zeta(3)P_1$ is a nonzero complex polynomial by Apéry's theorem. Apply (3), or use nonvanishing directly if the specialized polynomial is constant. Removing every restriction on the degree in the base value and allowing the height bound to grow without limit would already exclude every polynomial relation on $\zeta(3)$ alone.

### 7.1. Positive-power height with the base value included

For fixed $J,D$ the **simultaneous** result (2) also holds at $s=3$ for
$$
 P_0(Z_{n,J})+\zeta(3)P_1(Z_{n,J}),\qquad
 \max_i\deg P_i\le D,\qquad \max_i H(P_i)\le n^\varepsilon ,
$$
provided $P_i$ are integral and at least one is nonconstant. To verify this, the specialization to a polynomial in the moving variables remains nonconstant by irrationality. Each numerator coefficient used in §5.1 now has the form $(u+v\zeta(3))/C$ with fixed integer denominator $C$ and integers $u,v$ bounded by a fixed multiple of $(2R)^\varepsilon$. A nonzero such coefficient has modulus $\gg R^{-13\varepsilon}$ by the same irrationality measure. After normalization the sublevel threshold in (14) is at most $R^{-1/8+13\varepsilon}$ times a fixed polylogarithmic factor. This is below $R^{-1/9}$ if $\varepsilon<1/936$ and $R$ is large. The upper bounds in (12)–(13) increase by at most a fixed factor. There are $O(R^{2M\varepsilon})$ pairs to count. Choosing
$$
 0<\varepsilon<\min\{1/936,\ \kappa/(4M)\}
$$
leaves the power saving with $\delta=\kappa/3$. Pairs of constants that are not both zero separately give nonvanishing at every order, without the large absolute margin.

## 8. Scope and evidence

* Equations (1), (1a)–(1e) and (15) have short proofs. They give a full tail of derivative orders for their specified classes.
* Equations (2) and (3) use the longer argument in §§3–6. The crucial inputs are the complete local expansion (7), the formal difference argument (9)–(11), and the separation of the phases in (13). These steps merit independent review before formalization.
* The [OZDI-PDE source](https://github.com/randogelist/attack-on-stokes/blob/a363bcda9c160ce92abd4925c9979cdc652eff1d/OZDI_NONFULL_DENSITY_EQUIVALENCE/OZDI_NONFULL_DENSITY_EQUIVALENCE/main.lean) counts good numerical tuples as the **argument** increases. Its combinatorial proof has a general finite-prefix part that also applies to the present direction. Its arithmetic hypothesis for unrestricted polynomials is not established by the estimates here.
* The open numerical question at a fixed argument is whether a positive proportion, or even infinitely many, of the derivative orders give tuples passing **every** nonzero rational polynomial simultaneously. The assertions above do not settle it.
