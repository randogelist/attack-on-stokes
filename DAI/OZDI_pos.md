# OZDI_pos · Positive lower density of independent odd-zeta jets

19 December 2026 · DAI · Paper results

**Status.** The unrestricted positive-density assertion is open. The estimates below are paper arguments for the actual, undeformed zeta function. They use no CX assumptions. Only the previously checked Lean inputs identified in §6 have native work receipts.

See [OZDI_pos_Uniformity.md](OZDI_pos_Uniformity.md) for a larger degree range, a rank criterion combining all shifts and estimates for polynomials with few terms. The two notes use different height bounds.

## 1. The target and the partial result

Fix a nonempty finite pattern $I\subset\mathbb N_0^2$ of size $s$. Write

$$
 Z(r)=\bigl(\zeta^{(m)}(2r+2k+3)\bigr)_{(k,m)\in I},\qquad r=1,2,\ldots .
$$

Throughout, $\log$ is natural and $H(P)$ is the maximum absolute coefficient of an integer polynomial. We want

$$
 \boxed{\exists\delta_I>0\quad\forall N\gg_I1,\qquad
 M_I(N)=\max_{0\ne P\in\mathbb Z[X_1,\ldots,X_s]}
 \#\{1\le r\le N:P(Z(r))=0\}\le(1-\delta_I)N.}
 \tag{P}
$$

In fact $M_I(N)$ counts exactly the dependent tuples. For each such tuple choose an integer relation and multiply the finitely many relations. The product is nonzero and vanishes on all dependent tuples. The empty product is 1. No nonzero rational polynomial vanishes at an independent tuple.

**A growing range of tests.** Pad $I$ by including, at each offset $k$, every order from zero up to the largest order present there. Let $b$ be the padded size and $p=p_b$ the $b$-th prime. For large integer $R$, put

$$
 \begin{aligned}
 D&=\left\lfloor\left(\frac{s!\log R}{4\log p}\right)^{1/(s+1)}\right\rfloor,
 & M&=\binom{s+D}{s},\\
 K&=p^D,
 & T&=\left\lfloor\frac{R}{16 M K^2(1+\log K)}\right\rfloor .
 \end{aligned}
 \tag{1}
$$

For all but at most $R^{1/4+o(1)}$ shifts $R\le r<2R$, the following holds simultaneously for **every** nonzero integer polynomial in the indicated range.

$$
 \boxed{\deg P\le D,\qquad H(P)\le e^T
 \quad\Longrightarrow\quad
 |P(Z(r))|>H(P)(K+1)^{-2r}.}
 \tag{2}
$$

In particular there are at most $\sqrt R$ exceptional shifts for all sufficiently large $R$. Here $T=R^{1-o(1)}$, with an explicit formula in (1). The polynomial can change with the shift. Both the degree and the logarithmic height increase at prescribed rates.

For $(\zeta(2r+3),\zeta'(2r+3))$ we have $s=b=2$, $p=3$ and

$$
 D=\left\lfloor\left(\frac{\log R}{2\log 3}\right)^{1/3}\right\rfloor,\qquad
 T=\left\lfloor\frac{R}{16\binom{D+2}{2}\,9^D(1+D\log3)}\right\rfloor.
$$

This is a simultaneous statement for polynomials mixing the value and its derivative at the same odd argument. It gives no numerical starting point for the asymptotic estimate.

**CORRECTION:** In the finite-rank argument of [OZDI_asym_B-TIER.txt](OZDI_asym_B-TIER.txt), §§2–4, a single set of primes suffices for these unit-slope shifts. The coefficient of the largest integer index in a finite Dirichlet polynomial isolates the last block of every truncated kernel. The nested prime sets and the search for equal consecutive ranks can therefore be dropped. This is what allows the explicit degree in (1).

## 2. A lower bound from one fixed set of primes

Let $F(r)$ be the column of the $M$ monomials $Z(r)^\alpha$, including 1, for $|\alpha|\le D$. Ordinary Dirichlet convolution gives

$$
 F(r)=\sum_{n\ge1}v_n n^{-2r},\qquad
 \sum_n\|v_n\|_1\le M U^D
 \tag{3}
$$

with a constant $U\ge1$ depending only on $I$. Indeed the coordinate coefficients are $f_{k,m}(n)=n^{-2k-3}(-\log n)^m$, with $0^0=1$. Each has finite absolute sum, and we take $U$ at least the largest such sum.

We prove that a constant $0<\rho\le1$ depending only on $I$ satisfies

$$
 \max_{n\le K}|a\cdot v_n|\ \ge\ M^{-1}(\rho/2)^D
 \qquad(\|a\|_2=1,\ a\in\mathbb R^M).
 \tag{4}
$$

The matrix of the padded coordinate coefficients on the first $b$ primes is invertible. Multiplying each prime column by its prime cubed turns a row combination into a function
$\sum_k e^{-2kx}P_k(x)$ at $x=\log p_j$, with $\deg P_k$ at most the padded maximum order at $k$. A nonzero such function has at most $b-1$ distinct real zeros. To see this, divide by the exponential of one nonzero group and differentiate one more time than that polynomial's degree. Every other nonzero polynomial retains its degree because its exponential rate is now nonzero. Rolle's theorem and induction on the number of groups give the bound, starting with the polynomial root bound. Select $s$ prime columns $q_1,\ldots,q_s$ making the original $s$ rows invertible.

Restrict the coefficient series to integers $q^\nu=\prod_j q_j^{\nu_j}$ and replace each such integer by the formal monomial $x^\nu$. This preserves multiplication, since all factors of $q^\nu$ use the same primes. The coordinate power series have the form

$$
 z+Y(x),\qquad z_{k,m}=\mathbf1_{m=0},\qquad Y(x)=Ax+B(x),
$$

where $A=(f_i(q_j))_{i,j}$ is invertible, $B$ has order at least 2 and its component coefficient sums are at most $U$.

Here is an elementary inverse bound. Work modulo terms of degree greater than $D$, with norm $\|f\|_\rho=\sum_\alpha |f_\alpha|\rho^{|\alpha|}$ and maximum component norm for vectors. Put $L=\max(1,\|A^{-1}\|_\infty)$, using the maximum absolute row sum, $a_0=1/(2LU)$, and $\rho=a_0/(2L)$. Starting from $\phi_0=0$, set

$$
 \phi_{j+1}=A^{-1}(y-B(\phi_j)).
$$

All iterates have zero constant term and norm at most $a_0$ because $L(\rho+Ua_0^2)=a_0$. Successive differences gain at least one degree, so $\phi_{D+1}=\phi_D$ in the truncated ring and $Y(\phi_D)=y$ there.

For $P$ with coefficient row $a$, let $\Delta=\max_{n\le K}|a\cdot v_n|$. Every coefficient through degree $D$ of $P(z+Y(x))$ is bounded by $\Delta$, since $q^\nu\le p^D$ for $|\nu|\le D$. Substitute $\phi_D$. The resulting polynomial $P(z+y)$ has weighted norm at most $M\Delta$. Translation back by $-z$ gives

$$
 1\le\|a\|_1\le (2/\rho)^D M\Delta,
$$

proving (4). This uses no estimate for the arithmetic independence of logarithms.

## 3. Isolating one coefficient at every truncation

Let $\mathcal T\subset\{0,\ldots,T\}$ have $K^M$ elements, each supplied with a nonzero row $a_t\in\mathbb Z^M$. For $1\le n\le K$ define the rational matrix

$$
 B_n(t,:)=(1^{-2t}a_t,\ 2^{-2t}a_t,\ldots,\ n^{-2t}a_t).
$$

There is a single real unit row $u$ such that $(0,\ldots,0,u)$ belongs to the real row space of $B_n$ for every $1\le n\le K$.

**Proof.** Use the rational algebra of finite sums of symbols $[m]$, with $[m][l]=[ml]$. It is a domain because the largest nonzero indices multiply and their coefficients multiply. For each rational kernel column $q=(q_1,\ldots,q_K)$ of $B_K$ form

$$
 Q_q=\sum_{l\le K}q_l[l].
$$

If these columns spanned dimension $M$ over the fraction field, $M$ of them would have a nonzero determinant. Its indices are at most $K^M$. At the specialization $[l]\mapsto l^{-2t}$, every column is annihilated by $a_t\ne0$, so the determinant vanishes for all $K^M$ selected $t$. This is impossible for a nonzero real sum of at most $K^M$ exponentials of distinct real rates. The same Rolle argument as in §2 applies.

Clear denominators in a nonzero common left annihilator $w=\sum_{m\le m_*} w_m[m]$, with $w_{m_*}\ne0$. For every $q\in\ker_{\mathbb Q} B_n$, extend by zeros to get a kernel column of $B_K$. In $wQ_q=0$, the coefficient at index $m_*n$ is exactly

$$
 w_{m_*}q_n=0 .
$$

Indeed $ml=m_*n$ with $m\le m_*$ and $l\le n$ forces both equalities. Normalize $w_{m_*}$ to obtain $u$. Rational kernel vectors span the real kernel of a rational matrix, so orthogonality proves the assertion. $\square$

## 4. Counting exceptional shifts

Cover $[R,2R)$ by consecutive blocks of at most $T+1$ integers. Suppose one block, beginning at $B\ge R$, contains $K^M$ exceptional shifts $B+t$. Choose a witness row $a_t$ for each. Set $H=e^T$, $J=KM$. Then

$$
 \|a_t\|_\infty\le H,\qquad
 |a_t F(B+t)|\le H(K+1)^{-2(B+t)}.
$$

Obtain $u$ from §3. For each $n\le K$ choose real weights $z_t$, allowed to depend on $n$, such that

$$
 \sum_t z_t l^{-2t}a_t=\mathbf1_{l=n}u\quad (1\le l\le n),
 \qquad \sum_t|z_t|\le J\,J!\,H^{J-1}(K!)^{2TM}.
 \tag{5}
$$

For the bound, choose a nonsingular minor of size $h=\operatorname{rank} B_n\le J$ using basis rows. Every column in block $l$ has denominators dividing $l^{2T}$. Therefore the absolute determinant is at least $(K!)^{-2TM}$. Cofactors are bounded by $(h-1)!H^{h-1}$, and the target has entries at most one in modulus. Solving on the chosen columns by Cramer's rule gives (5) on all columns because the target lies in the row space.

Now sum the witness evaluations with these weights and multiply by $n^{2B}$. Earlier frequencies cancel, and (3) bounds the tail. For every $n\le K$,

$$
 |u\cdot v_n|\le J\,J!\,H^J (K!)^{2TM}(1+MU^D)
                  \left(\frac{K}{K+1}\right)^{2R}.
 \tag{6}
$$

The two contributions come respectively from the small witness evaluations and the frequencies $l>n$.

To compare (6) with (4), note that $K=R^{o(1)}$, $M=R^{o(1)}$ and $J=R^{o(1)}$. In particular

$$
 \begin{aligned}
 T(J+2M\log(K!)) &\le R/(8K),\\
 2R\log(1+1/K)&\ge R/K,\\
 \log\!\big[J\,J!(1+MU^D)M(2/\rho)^D\big]&=o(R/K).
 \end{aligned}
$$

Thus (6) contradicts (4) for all sufficiently large $R$. There are fewer than $K^M$ exceptional shifts per block. The number of blocks is at most $1+16MK^2(1+\log K)$. Finally

$$
 M\log K=\frac{\log p}{s!}D^{s+1}+O_I(D^s)
          =(\tfrac14+o(1))\log R .
$$

The product of the two bounds is $R^{1/4+o(1)}$, proving (2).

The constant $1/4$ can be replaced by any fixed $\theta\in(0,1)$ by taking $D=\lfloor(\theta s!\log R/\log p)^{1/(s+1)}\rfloor$. For fixed $I,D$, one may instead keep $K,M$ constant, take $T$ proportional to $R$ as in (1), and obtain only $O_{I,D}(1)$ exceptions in the dyadic interval.

**A larger degree with density one.** Even $\theta=1$ gives $o(R)$ exceptions if we count determinant terms more carefully. Each index of the determinant in §3 is an unordered product of $M$ integers from 1 to $K$. Thus $\binom{K+M-1}{M}$ selected shifts suffice in that argument. The logarithm of this bound is at most $M\log K-\log(M!)+O(M^2/K)$. At $\theta=1$, $M\log K\le\log R+O_I(D^s)$ and $\log(M!)=(s/s!+o(1))D^s\log D$. Covering the interval adds only $O_I(D+\log D)$ to the logarithm. This proves the claimed saving.

## 5. What would close positive density?

Order monomials by graded lexicographic order $\prec$, with any fixed ordering of the $s$ coordinates. Let $\mathbf1=(1,\ldots,1)$ and define the one-dimensional rank increment

$$
 e_r(d)=\mathbf1\!\left[
 Z(r)^{d\mathbf1}\notin
 \operatorname{span}_{\mathbb Q}\{Z(r)^\alpha:\alpha\prec d\mathbf1\}
 \right].
$$

There are only finitely many predecessors. Multiplying a dependence by $X^{\mathbf1}$ shows $e_r(d+1)\le e_r(d)$. If a nonzero relation has leading monomial $X^\beta$, multiply it by $X^{d\mathbf1-\beta}$ for $d\ge\max_i\beta_i$. Compatibility of the order with multiplication gives $e_r(d)=0$ for all such $d$. Conversely, any failure of this rank increment is a relation. Hence exactly

$$
 \boxed{1-\frac{M_I(N)}{N}
       =\inf_{d\ge1}\frac1N\sum_{r=1}^N e_r(d).}
 \tag{7}
$$

The infimum is taken for each fixed $N$. This avoids any exchange of infinite limits. For (P) it would suffice to prove a gain at $\delta_I N$ sites for arbitrarily large degrees **at each sufficiently large fixed $N$**. A single observed degree depending on $N$ does not suffice.

An alternative sufficient estimate combines all shifts in a single rational vector space. Let $W_{N,d}$ be the rational span of all the predecessor values at all $r\le N$ and define

$$
 h_{N,d}=\dim_{\mathbb Q}\left(
 \frac{W_{N,d}+\operatorname{span}_{\mathbb Q}\{Z(r)^{d\mathbf1}:r\le N\}}{W_{N,d}}\right).
$$

Then $h_{N,d}\le\sum_{r\le N}e_r(d)$, since a locally dependent column contributes nothing to the quotient. Consequently

$$
 \boxed{\liminf_{N\to\infty}\frac1N\limsup_{d\to\infty}h_{N,d}>0
 \quad\Longrightarrow\quad\text{(P)}.}
 \tag{8}
$$

This sufficient bound could lose rank through relations between different shifts. Equation (7) is the exact criterion.

There is also a precise statement of the residual obstruction using only (2). For each $r$, use (1) at its dyadic base $R=2^{\lfloor\log_2 r\rfloor}$, ignoring a fixed finite prefix. Count by $E_I(N)$ the dependent shifts $r\le N$ at which every nonzero integer relation exceeds the degree or height limit in (1). A dyadic sum of (2) gives

$$
 0\le M_I(N)-E_I(N)\le N^{1/4+o(1)} .
$$

Thus it suffices, and is necessary, to prove $\limsup_N E_I(N)/N<1$. The growing-range bound alone cannot do this. Even for a single value coordinate the target would give a positive lower density of transcendental odd-zeta values.

## 6. Link to the Lean-checked interfaces

The [OZDI_asym core](https://github.com/randogelist/attack-on-stokes/blob/d32b4db2a58ec504291d0f4a971e66629c16db1a/OZDI_asym/OZDI_asym/main.lean) has a [native work pass](https://github.com/randogelist/test/actions/runs/50429555849/job/155599406031) for fixed finite families. The [package record](../OZDI_asym/README.md) lists separate native work passes for [Growth](../OZDI_asym/OZDI_asym/Growth.lean), which supplies a growing schedule without a prescribed rate, and [Density](../OZDI_asym/OZDI_asym/Density.lean), which proves the fixed-family density limit and independence of sequences on infinite sets. The quantitative estimate (2) is a paper result. The unrestricted claim (P) remains open.

For a fixed strictly increasing schedule $k$, let $T_{r,\alpha}$ be the exact centered trace of the monomial $X^\alpha$ after shifting the labels by $r$. The [exact trace](https://github.com/randogelist/attack-on-stokes/blob/a4f8c9c8eb8955ba45bf17e37a307bed1b13e839/secondgen/PreLean/Spine/Admission/PAHVRBRExact.lean) is rational-linear in the polynomial, by the finite sums and the linearity of the gradient at a fixed tuple. The [summability equivalence](https://github.com/randogelist/attack-on-stokes/blob/a4f8c9c8eb8955ba45bf17e37a307bed1b13e839/secondgen/PreLean/Spine/Admission/PAHVRBRSummable.lean#L60-L67) says that a rational polynomial evaluates to zero exactly when its trace is summable. These are [checked interfaces](https://github.com/randogelist/test/actions/runs/50426276686/job/155588589252).

In (7) and (8) one may therefore replace every numerical monomial by the trace class $[T_{r,\alpha}]$ modulo $\ell^1$, keeping the scalars rational. Indeed every rational linear combination of the columns, including a combination across different shifts, is the trace of the corresponding sum of shifted monomials. Its class vanishes exactly when the same sum of numerical monomials vanishes. All finite ranks agree.

The remaining arithmetic question is whether these classes supply a positive proportion of rank increments uniformly through unbounded degree. Qualitative infinite rational rank of the odd values alone does not give that conclusion. Distinct prime square roots have infinite joint rational rank, yet each satisfies a quadratic equation.

## 7. A complementary positive proportion without a height bound

Fix a degree $D_0\ge1$, write $m=\binom{s+D_0}{s}$ and $K_0=p^{D_0}$. There are $c>0$ and $R_0$, depending only on $I,D_0$, such that **every** nonzero complex polynomial of degree at most $D_0$ has at most $m-1$ integer shifts $r\ge R_0$ with

$$
 |P(Z(r))|\le c\,\|P\|_\infty K_0^{-2r}.
 \tag{9}
$$

Here the norm is the largest coefficient modulus. In particular any list of $L$ nonzero tests of that degree, selected separately for each interval if desired, clears this bound simultaneously at a fraction at least $1-L(m-1)/N$ of any $N$ consecutive shifts starting at or above $R_0$. One may take $L=\lfloor N/(2(m-1))\rfloor$ to retain at least half the shifts. For the pair $(\zeta,\zeta')$ and quadratic tests this allows $\lfloor N/10\rfloor$ tests with arbitrary coefficients.

**Proof.** By (4) the first $K_0$ coefficient columns span. Keep a column each time it increases the span and use the dual basis to form $m$ linear combinations $f_j$ of the monomial functions. All columns preceding the column dual to $f_j$ are annihilated by that row. Thus, after reordering,

$$
 f_j(r)=x_j^r(1+o(1)),\qquad K_0^{-2}\le x_1<\cdots<x_m\le1,
$$

where $x_j=n_j^{-2}$ for the selected index $n_j$. The error bound follows from (3).

For increasing nonnegative integers $r_i$ one has

$$
 \det(x_j^{r_i})\ \ge\
 \prod_{j<k}(1-x_j/x_k)\,\prod_i x_i^{r_i}.
 \tag{10}
$$

For the induction, divide row $i$ by $x_1^{r_i}$, then subtract the preceding row in descending order of $i$. Expand along column 1 and factor $z_j-1$, where $z_j=x_j/x_1>1$, from each remaining column. The new entries are $\sum_{t=r_{i-1}}^{r_i-1}z_j^t$ for $i,j\ge2$. Expand by rows. All determinants are positive by induction, which works for any strictly increasing positive bases. Retaining only $t_i=r_i-1$ and restoring the factors gives (10), starting with equality for $m=1$.

Set $\Delta_x=\prod_{j<k}(1-x_j/x_k)>0$. Every permutation product of the powers is at most $\prod_i x_i^{r_i}$ by rearrangement. For $r_1\ge R_0$ large enough, the uniform relative errors therefore give

$$
 |\det(f_j(r_i))|\ge(\Delta_x/2)\prod_i x_i^{r_i}.
$$

Write $P(Z(r))=\sum_j b_j f_j(r)$, with $\max_j |b_j|\ge c_0\|P\|_\infty$ for a fixed $c_0>0$ by invertibility. If (9) held at all $m$ shifts, replacing any column in this determinant by the evaluations would give a determinant of modulus at most

$$
 m!\,2^{m-1} c\,\|P\|_\infty\prod_i x_i^{r_i}.
$$

Indeed $K_0^{-2r_i}\le x_j^{r_i}$ for the column replaced and the other entries are at most $2x_j^{r_i}$ in modulus. Cramer's rule contradicts the lower bound on $\max_j|b_j|$ for $c<c_0\Delta_x/(2^m m!)$. This proves (9). The count $m-1$ is sharp over complex coefficients because any $m-1$ prescribed evaluation equations admit a nonzero solution in $m$ unknowns.

The two estimates can be used together. On $[R,2R)$, add any list of at most $\lfloor R/(2(m-1))\rfloor$ tests of fixed degree $D_0$ to the entire growing range in (2). At least $R/2-R^{1/4+o(1)}$ shifts pass both. This still leaves open the simultaneous exclusion of every rational relation in (P).
