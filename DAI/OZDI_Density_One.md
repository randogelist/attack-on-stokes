# Density one for growing polynomial tests on odd-zeta derivatives

19 December 2026 · [Growing box checked on Leaner-02](https://github.com/randogelist/test/actions/runs/50437463500/job/155625504895) · [Endpoint register](OZDI_Density_One_B-TIER.txt) · [Lean source](../OZDI_asym/OZDI_asym/DensityOne.lean)

For integer shifts $r\ge3$ let
$$
 d_r=\left\lfloor\sqrt{\log\log r}\right\rfloor,\qquad
 Z_r=\left(\zeta^{(m)}(2r+2k+3)\right)_{0\le k,m\le d_r}.
$$
Here $\zeta^{(0)}=\zeta$ and every derivative is in the complex argument of zeta. All logarithms are natural. Write $H(P)$ for the maximum modulus of the ordinary monomial coefficients, including the constant term.

## 1. Simultaneous density theorem

**There is one set $G$ of natural density one** such that for every $r\in G$ and every nonzero integer polynomial in the $(d_r+1)^2$ coordinates,
$$
 \boxed{\quad \deg P\le d_r,\quad H(P)\le \exp(r/\log r)
 \quad\Longrightarrow\quad
 |P(Z_r)|> H(P)(\log r)^{-r}.\quad}                                   \tag{1}
$$
Degree means total degree. Let $E$ be the set of shifts $r\ge3$ where at least one such polynomial fails (1). Then, for every $\varepsilon>0$,
$$
 \#(E\cap[3,N])=O_\varepsilon(N^\varepsilon).                          \tag{2}
$$
Thus the successful proportion tends to one even along prime shifts, along perfect squares and along any set with at least $cN^\alpha$ elements up to $N$ eventually, for fixed $c,\alpha>0$. Also $\sum_{r\in E}r^{-a}<\infty$ for every $a>0$, by dyadic summation with $\varepsilon<a$.

The order of quantifiers allows a different polynomial at every shift. A single good shift passes **all** the tests in its box simultaneously. Rational polynomials can be tested after clearing denominators and passing to a primitive integral representative. No RH, automorphic GRH, Ball–Rivoal hypothesis or numerical independence assumption enters the proof.

For any fixed finite pattern $I$, the same $G$ works once $I\subseteq[0,d_r]^2$. In particular the conclusion eventually covers all mixed polynomials in $\zeta(2r+3)$ and $\zeta'(2r+3)$ within the degree and height limits.

**Scope.** The conclusion concerns growing finite tests. At a particular shift it does not exclude higher-degree or larger-height relations. Even for a single coordinate it does not imply transcendence. Section 6 gives a separate estimate allowing arbitrary complex coefficients when a single polynomial is used across the shifts.

## 2. A coefficient estimate with explicit dependence on the pattern

Work first on $R\le r<2R$ with large integer $R$. Take
$$
 t=\lfloor\sqrt{\log\log(2R)}\rfloor,\qquad b=(t+1)^2,\qquad
 m_0={b+t\choose t},\qquad K=p_b^t,\qquad J=K m_0 ,
$$
where $p_b$ is the $b$-th prime. Use the full square of labels $0\le k,m\le t$ throughout the block, padding with unused variables. At $n\ge1$ put
$$
 f_{k,m}(n)=n^{-2k-3}(-\log n)^m,\qquad 0^0=1.
$$
Termwise differentiation of the absolutely convergent zeta series gives the jet components as $\sum_n f_{k,m}(n)n^{-2r}$. With $U=2t!$, every $\sum_n |f_{k,m}(n)|$ is at most $U$ since $(\log n)^m\le m!n$. Let $F(r)$ be the column of all monomials of degree at most $t$ in these components, including 1. Dirichlet convolution gives
$$
 F(r)=\sum_{n\ge1}v_n n^{-2r},\qquad
 \sum_n\|v_n\|_1\le m_0 U^t.                                        \tag{3}
$$

We need a bound for every real or complex coefficient row $a$, independent of the size of its first nonzero Taylor coefficient. We prove
$$
 \max_{n\le K}|a v_n|\ \ge\ m_0^{-1}(\rho/2)^t\,\|a\|_\infty,
 \qquad 0<\rho\le1,\qquad \log(1/\rho)=O(b^3).                       \tag{4}
$$
The control on $\rho$ permits the pattern itself to grow.

### 2.1. The matrix of prime coefficients

Let $A_{(k,m),j}=f_{k,m}(p_j)$ for $1\le j\le b$. Order rows by increasing $y_k=2(t-k)$, then by increasing $m$. Put $x_j=\log p_j$. Removing signs and the column factors $p_j^{-2t-3}$ leaves $x_j^m e^{y_k x_j}$. We claim
$$
 |\det A|\ \ge\
 \frac{p_b^{-b(2t+3)-b(b-1)/2}}{\prod_{n=0}^{b-1}n!}.               \tag{5}
$$
For increasing, distinct positive $y_i,x_j$, expand $\det(e^{y_i x_j})$ by Cauchy–Binet, first with a truncated exponential series and then by passage to the limit. Each term is a product of two generalized Vandermonde determinants divided by positive factorials. These determinants are positive. Indeed monomials with distinct nonnegative exponents form a system in which a nonzero combination of $b$ terms has at most $b-1$ distinct positive roots by Rolle's theorem after division by the smallest power. The determinant therefore has constant sign on increasing positive points. Evaluating at a geometric progression gives the positive sign by the ordinary Vandermonde formula.

Keeping just exponents $0,\ldots,b-1$ bounds the determinant below by $\Delta(x)\Delta(y)/\prod_{n=0}^{b-1}n!$, where $\Delta$ is the product of pairwise differences over all ordered pairs $i<j$. Now let each group of $t+1$ increasing $y$-points coalesce at its assigned $y_k$, approaching zero from above where necessary. Divide by the within-group Vandermonde products first. Taylor expansion in the rows gives the derivative rows divided by $m!$ in the limit. Restoring those factorials only increases the lower bound. Between groups all limiting differences are at least 2, and $x_j-x_i\ge1/p_b$ for $j>i$. Restoring the prime factors proves (5).

With $L=\max(1,\|A^{-1}\|_\infty)$ using the maximum absolute row sum, the cofactor formula gives $\log L=O(b^3)$ since $p_b\le2^b$ by Bertrand's postulate and every entry is at most $U$ in modulus.

### 2.2. Inverting the first coefficients

Restrict the series to integers $p^\nu=\prod_{j=1}^b p_j^{\nu_j}$ and replace $p^\nu$ by the monomial $x^\nu$. This preserves convolution since every factor of $p^\nu$ involves only these primes. The coordinate series become $c+Ax+B(x)$ where $c_{k,m}=\mathbf1_{m=0}$, $B$ has order at least 2 and its component coefficient sums are at most $U$.

Work modulo degree $>t$ with the submultiplicative norm $\|f\|_\rho=\sum_\alpha |f_\alpha|\rho^{|\alpha|}$ and maximum component norm on vectors. Set $a_0=1/(2LU)$ and $\rho=a_0/(2L)$. Starting with $\phi_0=0$ iterate
$$
 \phi_{j+1}=A^{-1}(y-B(\phi_j)).
$$
The iterates have zero constant term and norm at most $a_0$, since $L(\rho+Ua_0^2)=a_0$. Each successive difference gains at least one degree. Thus $\phi_t$ solves $A\phi+B(\phi)=y$ through degree $t$.

Let $P$ have row $a$ and put $\delta=\max_{n\le K}|a v_n|$. The coefficients of $P(c+Ax+B(x))$ through degree $t$ are bounded by $\delta$, since $p^\nu\le p_b^t$ there. Substitution of $\phi_t$ now gives $\|P(c+y)\|_\rho\le m_0\delta$. Translation back by $-c$ costs at most $(2/\rho)^t$ in the unweighted coefficient sum. This proves (4), since $\rho=1/(4L^2 U)$ and $\log U=O(t\log(2t))$.

## 3. Handling a different polynomial at every shift

We need a common row for many different witnesses. The finite Dirichlet polynomial argument below works for any nonzero integer rows.

Choose $K^{m_0}$ distinct integer offsets $u$ in a single block and a nonzero integral row $a_u$ of length $m_0$ at each offset. For $1\le n\le K$ form the rational matrix $B_n$ with rows
$$
 B_n(u,:)=(a_u,2^{-2u}a_u,\ldots,n^{-2u}a_u).
$$
There is a single real row $w$ with $\|w\|_\infty=1$ such that $(0,\ldots,0,w)$ is in the row space of $B_n$ for every $n\le K$.

To prove this, use the rational algebra of finite sums of symbols $[l]$ with $[l][n]=[ln]$. It is a domain because the largest nonzero indices and their coefficients multiply. For each column $q=(q_1,\ldots,q_K)$ in the rational kernel of $B_K$, form the column $Q_q=\sum_{l\le K}q_l[l]$. If these columns spanned dimension $m_0$ over the fraction field, a nonzero determinant of $m_0$ such columns would have support among the integers $1,\ldots,K^{m_0}$. At $[l]\mapsto l^{-2u}$ it vanishes at all selected offsets because $a_u$ is a common nonzero left null row. A nonzero sum of $K^{m_0}$ or fewer exponentials with distinct real rates cannot have that many distinct real zeros, by the same Rolle argument.

Hence a nonzero common left annihilator exists. Clear denominators and take its last nonzero coefficient row $w_*$ at index $j_*$. For a kernel column of $B_n$, extend by zeros to a kernel column of $B_K$. The coefficient at $j_* n$ in the product of the annihilator with its column is exactly $w_*q_n$, because $j\le j_*$ and $l\le n$ force $j=j_*$ and $l=n$ if $jl=j_*n$. Thus $w_*q_n=0$. Rational kernel vectors span the real kernel of a rational matrix. Normalizing $w_*$ proves the claim.

## 4. Counting the exceptions

Set
$$
 T=\left\lfloor\frac{R}{16m_0K^2(1+\log K)}\right\rfloor,\qquad H=e^T.
$$
Since $b=O(\log\log R)$, the elementary estimate $p_b=O(b\log(2b))$ from Chebyshev's prime bounds gives
$$
 \log K=O(t\log(2t)),\qquad \log m_0=O(t\log(2t)).
$$
In particular $K,m_0,J=(\log R)^{o(1)}$, meaning that each has this upper bound. For large $R$ this implies $T\ge 2R/\log R$ and $(K+1)^2\le\log R$. Consequently each failure of (1) in this range gives an integral row with
$$
 0<\|a_r\|_\infty\le H,\qquad |a_r F(r)|\le H(K+1)^{-2r}.             \tag{6}
$$

Partition $[R,2R)$ into consecutive blocks of $T+1$ integers, allowing a shorter final block. Suppose one block, beginning at $B$, has at least $K^{m_0}$ exceptional sites. Choose $K^{m_0}$ of them, denote their offsets by $u$, and write $a_u$ for their witness rows at $B+u$. Section 3 gives one row $w$ for all $1\le n\le K$. For each $n$ we can choose weights $z_u$ depending on $n$ so that
$$
 \sum_u z_u l^{-2u}a_u=\mathbf1_{l=n}w\quad(1\le l\le n),\qquad
 \sum_u |z_u|\le J\,J!\, H^{J-1}(K!)^{2Tm_0}.                          \tag{7}
$$
Indeed, take a nonsingular minor of size the rank, at most $J$, and use its basis rows. The denominator of a column in block $l$ divides $l^{2T}$. Each block has at most $m_0$ columns, so the determinant has modulus at least $(K!)^{-2Tm_0}$. Cramer's rule with target entries bounded by one gives (7). The other columns then agree because the target lies in the row space.

Apply these weights to the evaluations in (6) and multiply by $n^{2B}$. By (3) and (7), the terms through $n$ give exactly $wv_n$. Later terms are bounded using $n/l\le K/(K+1)$ for $l>n$. Together with the evaluation error this yields
$$
 |wv_n|\le J\,J!\,H^J(K!)^{2Tm_0}(1+m_0U^t)
             \left(\frac K{K+1}\right)^{2R}.                         \tag{8}
$$
The comparison of (8) with (4) uses three bounds.
$$
 \begin{aligned}
 T\big(J+2m_0\log(K!)\big)&\le R/(8K),\\
 2R\log(1+1/K)&\ge R/K,\\
 \log\!\big[J\,J!(1+m_0U^t)m_0(2/\rho)^t\big]&=o(R/K).
 \end{aligned}
$$
For the last line use $\log(1/\rho)=O(b^3)$, $\log U=O(t\log(2t))$ and the estimates for $J$. Thus (8) for every $n\le K$ contradicts (4) for the normalized $w$.

There are fewer than $K^{m_0}$ exceptions in each of at most $1+16m_0K^2(1+\log K)$ blocks. The logarithm of their product is at most $(\log R)^{o(1)}$, so the exceptional count is at most $R^{o(1)}$. For any fixed $\varepsilon>0$ the count in each sufficiently late range is at most $R^{\varepsilon/2}$. Summing this geometric bound through the last range, including a partial range, proves (2). The initial finitely many shifts have no effect on density.

## 5. A uniform version for intervals

For a large fixed length $N$, take
$$
 d=\lfloor\sqrt{\log\log N}\rfloor,\quad
 0\le k,m\le d,\quad \deg P\le d,\quad H(P)\le e^{\sqrt N}.
$$
With this **same box throughout the interval**, uniformly for integers $a\ge0$, at most $N^{1/2+o(1)}$ sites in $a<r\le a+N$ admit even one nonzero integer test with
$$
 |P(Z(r))|\le H(P)(\log N)^{-r}.                                     \tag{9}
$$
Here $Z(r)$ uses the fixed square of labels for this interval.

To see this, use $t=d$ and its corresponding $K,m_0,J$. Discard the first
$\lceil32m_0 K^2(1+\log K)(1+\sqrt N)\rceil=N^{1/2+o(1)}$ offsets. Keep $t=d$ and $K,m_0,J$ fixed by $N$ throughout. Divide the remaining offsets into dyadic ranges starting at that cutoff, doubling each time. Use their left endpoints as $R$ in §4. The actual block start $B$ is at least $R$, and $T\ge\sqrt N$. The bound $(K+1)^2\le\log N$ holds for large $N$. The estimates (6)–(8) therefore apply with $N^{o(1)}$ exceptions over all the ranges. This proves (9). This uniform version does not assert a uniform interval bound with the box growing in the absolute shift $r$ when $a$ is unbounded.

## 6. A second result with no height restriction

Fix any nonempty finite pattern $I$. At each occurring offset $k$ include the derivative orders from 0 to the largest one used there. Let $b_I$ be this padded size and $p=p_{b_I}$. For every $D\ge1$ there is the following estimate with one constant depending only on the pattern.
$$
 \boxed{\quad
 \sup_{\substack{0\ne P\in\mathbb C[X_I]\\\deg P\le D}}
 \#\left\{r\ge1:|P(Z_I(r))|\le H(P)(2p^D+1)^{-2r}\right\}
 \le C_I p^D.\quad}                                                  \tag{10}
$$
Thus the maximum number of zeros among shifts $1,\ldots,N$, when restricted to one polynomial of degree $\le\lfloor(1-\varepsilon)\log_p N\rfloor$ with $0<\varepsilon<1$, is $O_I(N^{1-\varepsilon})$. The polynomial may be chosen separately for each $N$ and may have arbitrarily large coefficients. For any finite list with $\sum_P p^{\deg P}=o(N)$ and all degrees positive, a fraction $1-o(1)$ of shifts in any interval of length $N$ passes every test on the list. Nonzero constants pass automatically. This is a different quantifier from (1), which tests the whole integer box at each good site.

### Proof of (10)

Use §2 with the fixed padded pattern and degree cutoff $D$. The prime matrix is invertible by the identical confluent determinant argument, now using $y_k=2(\max k-k)$ and possibly different group sizes. Put $K=p^D$, $L=2K$. Normalize $H(P)=1$. By (3)–(4) there are constants $A_I,B_I\ge1$ such that
$$
 P(Z_I(r))=\sum_{l\ge1}a_l x_l^r,\quad x_l=l^{-2},\qquad
 \sum_l|a_l|\le A_I^D,\qquad
 \max_{j\le K}|a_j|\ge B_I^{-D}.
$$
The constants absorb the number of padded monomials, at most $(b_I+1)^D$. Write $y=x_{L+1}$. Fix a positive integer $R$. Suppose $L$ distinct shifts $r_i\ge R$ satisfy the inequality in (10). For each $j\le K$ choose a nonzero real polynomial
$$
 q(z)=\sum_{i=1}^L d_i z^{r_i-R}
$$
vanishing at $x_l$ for $1\le l\le L,\ l\ne j$. There are fewer equations than unknowns. The quotient $S(z)=q(z)/\prod_{l\ne j,\,l\le L}(z-x_l)$ has coefficients all of one sign, ignoring zeros. Indeed multiplication by $z-a$ for $a>0$ adds at least one sign change. In increasing order of degree the coefficient at the first exponent of each sign run has the opposite sign to that run, and the final leading coefficient has the last run's sign. Since $q$ has at most $L-1$ changes, removing the $L-1$ positive roots leaves none. In particular $q(x_j)\ne0$, so normalize $q(x_j)=1$.

The weighted sum of absolute coefficients is submultiplicative. Since $y\le x_j$ and $S$ has one sign, we have
$$
 \sum_i|d_i|y^{r_i-R}
 \le \prod_{l\ne j,\,l\le L}\frac{x_l+y}{|x_l-x_j|}
 \le \prod_{l\ne j,\,l\le L}\frac{j+l}{|j-l|}
 =\frac{(L+j)!}{2(j!)^2(L-j)!}\le3^{2L}.
$$
The last inequality follows from the multinomial theorem. Sum the evaluations with weights $d_i$. All terms through $L$ except $a_jx_j^R$ disappear. Both the errors at the selected sites and the tail are controlled by the preceding inequality, so
$$
 |a_j|\le(1+A_I^D)3^{2L}(y/x_j)^R
        \le(1+A_I^D)3^{2L}4^{-R}.
$$
For $R=\lceil C'_I K\rceil$ with $C'_I$ sufficiently large, this contradicts the lower bound for the largest coefficient through $K$, since $D\le K$. There are at most $R-1$ earlier sites and fewer than $L$ later exceptions. This proves (10).

## 7. The Lean proof of (1)–(2)

The Lean proof uses the moving box in (1). A direct differentiation argument gives a lower bound sufficient for late dyadic shells. The [Lean endpoint](https://github.com/randogelist/attack-on-stokes/blob/3e646b344a9b9357acf03839dfbaa317d16d7cf0/OZDI_asym/OZDI_asym/DensityOne.lean#L189) is `Secondgen.Admission.OZDI_Density_One_unconditional`.

### 7.1. A single scale for all bounds

On the shell $R=2^i$, let $t=d_{2R}$, $b=(t+1)^2$, and set
$$
 s=\lfloor i^{1/16}\rfloor,\quad L=(t+2)^6,\quad U=R/s^6,\quad B=\exp(s^9).
$$
Eventually both the number of monomials and $L^{t+1}$ are at most $s$. We take block diameter $\lfloor U\rfloor$ and threshold $s^s$. The logarithmic cost is at most $(6+s)\log s=o(i)$. The proof uses four integer square roots and $s^{16}\le i$.

### 7.2. Recovering a jet row from small primes

Take $b$ distinct primes $p\le L$. Their logarithms lie in $[0,s]$ and are separated by at least $1/s$. Suppose a complex row $a$ satisfies $|\sum a_{k,m}f_{k,m}(p)|\le\delta$ at all these primes. Multiply by $p^3$, absorb the signs $(-1)^m$, and take real and imaginary parts separately. Each resulting real function
$$
 F(x)=\sum_{k=0}^t\sum_{m=0}^t c_{k,m}x^m e^{-2kx}
$$
is bounded at these nodes by $\delta s^3$. Its Lagrange interpolant $g$ has degree at most $s$ and coefficients bounded by $H=\delta s^3 e^{s^4}$. Indeed each normalized linear factor has coefficient sum at most $s(1+s)$.

Let $N_k$ count the slots allowed in frequency $k$, initially $t+1$. Choose any $\ell$ with $N_\ell>0$. Apply $\frac{d}{dx}+2\ell$ to both $F$ and $g$. Rolle's theorem for $e^{2\ell x}(F-g)$ loses at most one agreement point. The new row is
$$
 c'_{k,m}=2(\ell-k)c_{k,m}+(m+1)c_{k,m+1}.
$$
Only $N_\ell$ needs to decrease. The polynomial coefficient bound grows by at most $E=e^{s^5}$, which also bounds the cost of evaluating a polynomial at a point of $[0,s]$ relative to its coefficient bound.

In reverse order, for $k\ne\ell$ solve the triangular recurrence from high powers down using $|2(\ell-k)|\ge2$. For $k=\ell$ recover all positive powers by division by $m+1$. A single agreement point before differentiation then determines $c_{\ell,0}$. These operations together cost at most another factor $E$. Thus induction on $\sum_k N_k$ gives $|c_{k,m}|\le HE^{2b}$. Intermediate agreement points require no lower bound on spacing. Combining the two real projections gives $\|a\|_\infty\le\delta B$.

### 7.3. Passing from the grid to all monomials

Write $C_P(n)$ for the Dirichlet coefficient of $P$ evaluated on the jets. The prime derivation on arithmetic functions sends $C_P$ to $n\mapsto (1+v_p(n))C_P(pn)$ for $n>0$. It satisfies the product rule for Dirichlet convolution. In the chain rule, the divisor $n$ contributes
$$
 \sum_{j\in[0,t]^2} C_{\partial_j P}(n)f_j(p).
$$
All other terms use proper divisors. For $1\le d\le t$ and $\deg P\le d$, a bound $\delta$ on $|C_P(n)|$ through $L^d$ therefore controls every first partial through $L^{d-1}$ by induction on $n$, at cost at most $B^{8s}$. Descending in degree and using the coefficient at 1 for the constant term gives
$$
 \max_e |[X^e]P|\le\delta B^{(8s+4)d}.
$$
Since $e^{-U}B^{(8s+4)t}<1$ eventually, any row with one coefficient of modulus one has a Dirichlet coefficient of modulus at least $e^{-U}$ at some $1\le n\le s$. This is the finite assertion `Detect`.

### 7.4. Common row and counting

The proof of the common row uses determinants whose rows can come from different prefix lengths. If no row worked, the last components of the kernels for the successive prefixes would together span the coefficient space. Choose a basis from these components. After evaluating the associated columns at the selected offsets, each determinant vanishes against the nonzero witness row there. Its expansion has at most $s^s$ distinct exponential bases. The product of the chosen last indices gives the unique smallest exponential base with nonzero coefficient, contradicting the zero count. The rectangular minor and denominator estimates now give the weights. The tail and evaluation error force every coefficient through $s$ below $e^{-U}$, contradicting detection. The shell cost then gives the subpower count and the density limit by summation.

### 7.5. The $1-\delta$ form

The Lean definition of `goodCount N` counts good sites among $1,\dots,N$. The first two sites are included because admissibility starts at 3. For every real $\delta>0$ the theorem `OZDI_Density_One_one_sub_delta` gives
$$
 \#\{1\le r\le N:r\in G\}>(1-\delta)N
 \qquad\text{for all sufficiently large }N.
$$
The set $G$ is chosen before $\delta$. The jets at a good site are the actual iterated derivatives of $\zeta$ at $2(k+r)+3$. The tests have integral coefficients, total degree and coordinate labels bounded by $d_r$, and height at most $e^{r/\log r}$. This result makes no assertion about relations outside this box.

## 8. Evidence and limits

The [Lean core](https://github.com/randogelist/attack-on-stokes/blob/d32b4db2a58ec504291d0f4a971e66629c16db1a/OZDI_asym/OZDI_asym/main.lean#L15-L22) establishes a common tail for each fixed finite family. The [growth theorem](https://github.com/randogelist/attack-on-stokes/blob/d32b4db2a58ec504291d0f4a971e66629c16db1a/OZDI_asym/OZDI_asym/Growth.lean#L11-L16) gives an existential nondecreasing unbounded schedule. [Density.lean](https://github.com/randogelist/attack-on-stokes/blob/39a65fc95e4c8e789523421be5ec49aebe694d61/OZDI_asym/OZDI_asym/Density.lean) treats the uniform limit for fixed families and independence of sequences modulo finite exceptions. The [fixed-degree bound](OZDI_UNIFORM_DENSITY_B-TIER.txt) gives the sharper late count for each fixed pattern and degree. Its cutoff depends on both. The [unconditional Lean theorem](https://github.com/randogelist/attack-on-stokes/blob/3e646b344a9b9357acf03839dfbaa317d16d7cf0/OZDI_asym/OZDI_asym/DensityOne.lean#L189) proves (1)–(2) for the growing integer box. Its [request](https://github.com/randogelist/test/blob/e998c32d75b0f64ad7e31857e432fc5683207991/requests/ozdi-density-one-3e646b344a-e02.json) passed the [native work check](https://github.com/randogelist/test/actions/runs/50437463500/job/155625504895) on `leaner-e-02`. The worker's Lean dependency report lists only `propext`, `Classical.choice` and `Quot.sound`. The interval and height-free reductions for (9)–(10) still have explicit premises in Lean. See the [register](OZDI_Density_One_B-TIER.txt) for the separate build records and scope.

Unrestricted numerical algebraic independence would require the exclusion of every nonzero rational polynomial at a good site. Neither estimate supplies that conclusion. In particular a different unbounded-height polynomial chosen at every site falls outside (10).
