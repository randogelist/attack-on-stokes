# OZDI_pos · Growing polynomial tests and one rational rank for all shifts

19 December 2026 · DAI · Paper results

**Status.** It remains open whether the shifts with algebraically independent numerical tuples have positive lower density. The results below are on paper. They give a larger simultaneous test range for the actual odd-zeta derivatives, an exact criterion for the unrestricted question and a bound for moving relations with few terms. No new Lean build is claimed.

## 1. What changes

Fix a nonempty finite pattern $I=\{(k_i,m_i):1\le i\le s\}$ of distinct pairs of nonnegative integers. Write

$$
 Z_{r,i}=\zeta^{(m_i)}(2r+2k_i+3),\qquad
 c_i=\mathbf1_{m_i=0},\qquad Y_r=Z_r-c.
$$

Shifts $r$ are positive integers. Let $g_I(N)$ count the shifts $1\le r\le N$ at which $Z_r$ is algebraically independent over $\mathbb Q$. Our goal is

$$
 \liminf_{N\to\infty}g_I(N)/N>0.
 \tag{P}
$$

**Result A.** There is an effective $\gamma_I>0$ such that, except at $O_I(R^{3/4})$ shifts in $[R,2R)$, every nonzero integer polynomial with

$$
 \deg P\le D=\lfloor R^{\gamma_I}\rfloor,\qquad
 H(P)=\max_\alpha |P_\alpha|\le e^{\sqrt R}
$$

satisfies

$$
 \boxed{|P(Z_r)|>(2p)^{-2Dr}.} \tag{1}
$$

Here $p$ is the last prime used in §2. The exceptional set is common to all these tests. The coefficients and the polynomial may change with the shift. A second version permits arbitrary total degree under a bound on the order at $c$ and the sizes of the centered coefficients.

Section 7 proves that one may take $\gamma_I=1/(4\Gamma+1)$, with $\Gamma$ given in (17). For the pair $(\zeta,\zeta')$ at a common odd argument, $\gamma_I=1/105$. Sections 2–4 give a shorter argument using the classical lower bound on linear forms in logarithms, with a different exponent.

**Result B.** For every fixed $N$, one explicit rational rank $R_{N,d}$ for each degree $d$ recovers $g_I(N)$ exactly. The ranks combine all sites and can be taken on the exact AHVR trace classes. The construction in §6 avoids a loss from relations between different sites. An estimate on these ranks for arbitrarily large degrees at each large fixed $N$ would settle (P).

**Result C.** With at most $k$ fixed monomials, arbitrary exponents and coefficients governed by a common recurrence of order $a$, nonzero tests vanish at $O_{I,k,a}(N^{1-1/a})$ shifts up to $N$. Sections 8–9 prove the bound uniformly over the choices of exponents, coefficients and recurrence. Equation (25) treats fixed polynomials.

The earlier [OZDI_pos.md](OZDI_pos.md) permits much larger heights at smaller degrees. Result A uses a different tradeoff. Section 2 constructs the prime coordinates used below. The new step groups the possible coefficient magnitudes **before** counting cancellations.

## 2. Prime coordinates and a logarithmic spacing estimate

Include all orders $0,\ldots,\max m$ at each offset occurring in $I$. Let $b$ be the resulting size and $p_1<\cdots<p_b=p$ the first $b$ primes. In this section $Y$ denotes the padded vector. It has an absolutely convergent expansion

$$
 Y_r=\sum_{n\ge2}v(n)n^{-2r},\qquad
 v(n)_{k,m}=n^{-2k-3}(-\log n)^m.
$$

The $b$ vectors $v(p_j)$ are independent. Indeed any linear combination of the coordinate functions is an exponential polynomial in $x=\log n$ with each rate $-(2k+3)$ multiplied by a polynomial through the padded order. A nonzero such function has at most $b-1$ distinct real zeros. Divide by the exponential of one nonzero group and differentiate one more time than the degree of its polynomial. The remaining rates are nonzero and the degrees of their polynomials are preserved. Rolle's theorem and induction on the number of groups give the assertion.

Take invertible linear coordinates $V_i$ whose coefficients on those primes are $\delta_{ij}$. Construct $U_i$ successively from $V_i$. At each composite $n<p_i$ in increasing order subtract the current coefficient at $n$ times the product of the previously constructed $U_j$ with multiplicities given by the prime factorization of $n$. This product starts at $n$ with coefficient 1 and has zero prime coefficients. The resulting triangular polynomial change of variables has a polynomial inverse,

$$
 U=F(Y),\quad Y=G(U),\quad F(0)=G(0)=0,\qquad
 U_i(r)=p_i^{-2r}(1+O_I(\theta^r)),\quad 0<\theta<1.
 \tag{2}
$$

The error follows by absolute convergence and the next possible integer frequency. The coordinate changes are over $\mathbb R$. No rationality of their coefficients is assumed.

For $\alpha\in\mathbb N_0^b$ put $\lambda_\alpha=\sum_i\alpha_i\log p_i$. Unique factorization makes the rates distinct. We use the classical Baker–Wüstholz lower bound for nonzero linear forms in logarithms of fixed positive algebraic numbers with integer coefficients. In the present case it gives effective $c_I'>0$ and $A_I\ge1$ such that

$$
 |\lambda_\alpha-\lambda_\beta|\ge c_I' L^{-A_I}
 \quad(\alpha\ne\beta,\ |\alpha|,|\beta|\le L,\ L\ge1). \tag{3}
$$

Indeed the coefficients are integers of absolute value at most $L$, and the primes and the real branches of their logarithms are fixed. The input is used only for the spacings of rates. It supplies no independence estimate for arbitrary products of logarithms. See A. Baker and G. Wüstholz, [Logarithmic forms and group varieties](https://doi.org/10.1515/crll.1993.442.19), J. reine angew. Math. 442 (1993), 19–62.

## 3. An elementary bound on possible magnitudes

Let $v\in\mathbb R^m$ be arbitrary and let $A\ge1$. The positive numbers

$$
 |a\cdot v|,\qquad a\in\mathbb Z^m,\quad \|a\|_\infty\le A
$$

are covered by at most $m$ intervals of the form $[u/Q,u]$, with

$$
 Q=2m\,m!\,A^m. \tag{4}
$$

The intervals may lie arbitrarily close to zero. Only their number and relative widths matter.

Choose the largest remaining magnitude $u$, remove the interval $[u/Q,u]$ and repeat. If there are $m+1$ chosen rows, one row belongs to the span of later rows. Take an independent subset of the later rows spanning that row. Solving on a nonsingular integer minor expresses it with coefficients bounded by $m! A^m$ by Cramer's rule. Each later magnitude is less than $u/Q$ for the row under consideration. Its magnitude would therefore be at most $m\,m! A^m u/Q=u/2$, a contradiction. This argument allows the real vector $v$ to vary from one coefficient position to another.

## 4. Counting all cancellations in a growing class

Here the parameter $D\ge1$ is an integer and $t\ge1$ is real. Consider **every** integer polynomial in the centered variables

$$
 B(Y)=\sum_{\beta\in\mathbb N_0^s}a_\beta Y^\beta,
 \qquad |a_\beta|\le e^{t(1+|\beta|)},\qquad
 \exists\,|\beta|\le D\text{ with }a_\beta\ne0 .
 \tag{5}
$$

The polynomial may have any total degree. One can also allow formal series obeying (5), evaluated only where they converge as specified below. Ignore the added padded variables when evaluating $B$.

**Claim.** With

$$
 E_I=A_I+2b+3s+1,
$$

the number of integer shifts $r\ge1$ where some polynomial in (5) satisfies

$$
 |B(Y_r)|\le (2p)^{-2Dr}
 \tag{6}
$$

is $O_I(D^{E_I}(1+t))$. For series, count the initial shifts before the common convergence threshold as exceptional as well.

### 4.1. A coefficient that cannot be small

Write $B(G(U))=\sum_\alpha b_\alpha U^\alpha$. Each $b_\alpha$ is a fixed real linear form in the integers $a_\beta$ with $|\beta|\le|\alpha|$, because the coordinate changes have no constant term. Resubstitution by $F$ recovers $B$. Each coefficient of $F^\alpha$ for $|\alpha|\le D$ has modulus at most $C_I^D$, by taking absolute coefficient sums and choosing $C_I\ge1$. A nonzero integer coefficient through degree $D$ consequently forces

$$
 \max_{|\alpha|\le D}|b_\alpha|\ge e^{-C_1 D} \tag{7}
$$

for a constant $C_1$ depending only on $I$, absorbing the number of terms.

Choose $L=\lceil D\log_2(2p)\rceil$. Put

$$
 J=\binom{b+L}{b},\quad m=\binom{s+L}{s},\quad
 W_r=\max_{|\alpha|\le L}|b_\alpha|e^{-2r\lambda_\alpha}.
$$

By (7), $W_r\ge e^{-C_1D}p^{-2Dr}$.

### 4.2. A small value requires two comparable terms

For $r\ge C_2(1+t+D)$, with $C_2$ large depending only on $I$, the following bounds hold simultaneously for the class (5).

$$
 \begin{aligned}
 \tfrac12 e^{-2r\lambda_\alpha}
 &\le |U(r)^\alpha|\le 2 e^{-2r\lambda_\alpha}
                    &&(|\alpha|\le L),\\
 \sum_{|\alpha|> L}|b_\alpha U(r)^\alpha|&\le W_r/8,\qquad
 (2p)^{-2Dr}\le W_r/8 .
 \end{aligned} \tag{8}
$$

The first line uses $L\theta^r\ll_I D\theta^r$ in (2). For the second, the sum of absolute coefficients of $B(G)$ of degree $l\ge1$ is at most $e^t(C_3 e^t)^l$. Indeed only the terms $|\beta|\le l$ contribute, the number of such terms is bounded by an exponential in $l$, and each $G^\beta$ has absolute coefficient sum at most a fixed constant to the power $l$. Also $\|U(r)\|_\infty\le 2\cdot 2^{-2r}$. Thus the omitted terms sum to at most

$$
 2e^t(2C_3 e^t)^{L+1}2^{-2r(L+1)} .
$$

After division by the lower bound for $W_r$, its logarithm is at most $O_I(D(1+t))-2rD\log 2$, since $2^L\ge (2p)^D$. Increasing $C_2$ proves (8). Absolute convergence also justifies the substitutions for infinite series.

Choose a maximizing $\alpha$ in $W_r$. If (6) holds, (8) and the triangle inequality force some other $\beta$ among the $J$ retained positions to satisfy

$$
 \frac1{8J}\le
 \frac{|b_\beta|e^{-2r\lambda_\beta}}
      {|b_\alpha|e^{-2r\lambda_\alpha}}\le1 .
 \tag{9}
$$

Here both $\alpha,\beta$ index the transformed coordinates.

### 4.3. The possible crossing times occupy few shifts

Through degree $L$ the input vector has $m$ integer entries of modulus at most $A=e^{t(1+L)}$. Apply (4) separately to each of the $J$ coefficient positions. For a fixed ordered pair $\alpha,\beta$ and a fixed choice of their two magnitude intervals, $\log |b_\beta/b_\alpha|$ lies in an interval of length at most $2\log Q$. Thus (9) restricts $r$ to one interval of length at most

$$
 \frac{2\log Q+\log(8J)}{2|\lambda_\beta-\lambda_\alpha|}.
$$

There are at most $J^2m^2$ choices. This counts the union over **all** permitted tests, even ones changing arbitrarily with the shift. Including the initial shifts, the total number is at most

$$
 O_I\!\left(1+t+D+
 J^2m^2[1+D^{A_I}(\log Q+\log(8J))]\right)
 =O_I(D^{E_I}(1+t)).
 \tag{10}
$$

Here $J=O_I(D^b)$, $m=O_I(D^s)$ and $\log Q=O_I(D^{s+1}(1+t))$. This proves the claim.

### 4.4. Consequences for actual odd-zeta shifts

* To obtain (1) take $\gamma_I=1/(4E_I)$, $D=\lfloor R^{\gamma_I}\rfloor$ and $t=2\sqrt R$. For $B(Y)=P(c+Y)$, each coefficient is bounded by $\binom{s+D}{s}2^D e^{\sqrt R}\le e^t$ for large $R$. The translated polynomial is nonzero and has degree at most $D$. Equation (10) gives $O_I(R^{3/4})$ exceptional shifts, including the union over all such polynomials.
* At the same $D,t$, (10) includes all the higher-degree polynomials satisfying (5). In particular all polynomials with integral centered coefficients bounded by $e^{\sqrt R}$ and some nonzero term of order at most $D$ are included, with no total degree cap.
* For **fixed** $D$, take $t=\kappa_I(D)R$ with a sufficiently small positive constant. Then at least half the shifts in $[R,2R)$ satisfy the bound simultaneously for the entire class (5), even though this class has unbounded degree.
* More generally any choices with $D^{E_I}(1+t)=o(R)$ give a vanishing exceptional proportion. The exponent in (3) can be very large. These asymptotic bounds are not numerical certificates for small shifts.

A common centered monomial factor can first be divided out if the resulting coefficients satisfy (5). Each centered coordinate is nonzero by the constant sign of its series starting at 2. This observation preserves nonvanishing. The margin in (1) applies to the quotient when a factor has been removed.

### 4.5. An elementary alternative

Without (3), the distinct integers $\prod p_i^{\alpha_i}$ are at most $p^L$, so $|\lambda_\beta-\lambda_\alpha|\ge p^{-L}$. Replace $D^{A_I}$ in (10) by $p^L$. For example take

$$
 D=\left\lfloor\frac{\log R}{8\log p\,\log_2(2p)}\right\rfloor,
 \qquad t=2\sqrt R .
$$

The count is then at most $R^{5/8+o(1)}$. This logarithmic degree range uses only the elementary spacing between different integers. Section 7 goes further by applying divisibility to the coefficient rows.

## 5. A common stage for the finite centered AHVR reading

For the ordinary polynomials of (1), the successful shifts also admit one common stage in the [finite centered reading](https://github.com/randogelist/attack-on-stokes/blob/a4f8c9c8eb8955ba45bf17e37a307bed1b13e839/secondgen/PreLean/Spine/Admission/PAHVRBRDiagonalTest.lean#L30-L53). Write $P^{[r]}$ for the polynomial with the offset labels shifted by $r$, put $C_n=8\cdot4^n(X_{n,0}-1)-1$ and define

$$
 \mathcal R_{P,r}(n)=\operatorname{brRead}(C_nP^{[r]},n).
$$

Set $w=1/2$ and $\|P\|_w=\sum_\beta |[Y^\beta]P(c+Y)|w^{|\beta|}$. For sufficiently large $r$ depending only on $I$ and every $n\ge2$, we have

$$
 |\mathcal R_{P,r}(n)-(\log 2)(5/4)^nP(Z_r)|
 \le C_I\|P\|_w(5/9)^n.
 \tag{11}
$$

**Derivation of (11).** Apply the product rule from [the parent register, §72.3](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6436-L6481) in a centered box. Write $X_n$ for the truncation through $4^n$ terms and $b_n$ for the finite response. Both the exact and truncated translated tuples lie within $w/2$ of $c$ in maximum norm for sufficiently large $r$, uniformly in $n$. Indeed the absolute tails starting at 2 are $O_I(4^{-r})$. In that box $|P|$ and the sum of absolute first derivatives are bounded by $C_I\|P\|_w$, by summing the monomials and using $\sup_{h\ge1}h\,2^{1-h}<\infty$.

The jet truncation error is $O_I(4^{-n})$ by integral comparison. The finite binomial row at the translated labels is bounded by $C_I(5/4)^n$ by absolute summation with $\Lambda(q)\le\log q$. Thus

$$
 \begin{aligned}
 P^{[r]}(X_n)&=P(Z_r)+O_I(\|P\|_w4^{-n}),\\
 |b_n(P^{[r]})|&\le C_I\|P\|_w(5/4)^n.
 \end{aligned}
$$

Cancellation at 1 and 2 gives $C_n(X_n)=O((4/9)^n)$. Isolating the term at 2 in the response gives $b_n(C_n)=(\log 2)(5/4)^n+O((5/9)^n)$, since the terms with $q\ge3$ have the additional factor $(2/q)^{2n}$. Substitute these bounds into

$$
 \mathcal R_{P,r}(n)=C_n(X_n)b_n(P^{[r]})+P^{[r]}(X_n)b_n(C_n).
$$

The three error contributions are bounded by a constant times $\|P\|_w$ times $(5/9)^n$, $(5/16)^n$ and $(5/9)^n$, respectively. This proves (11), including when a translated label coincides with the multiplier label.

This bound is a paper estimate for varying polynomials. The cited Lean test has a polynomial-dependent eventual threshold. For the class in (1),
$\|P\|_w\le\binom{s+D}s e^{\sqrt R}(3/2)^D\le e^{2\sqrt R}$ eventually. At the successful shifts (1) gives $|P(Z_r)|>(2p)^{-4DR}$. It follows that simultaneously

$$
 |\mathcal R_{P,r}(n)|>1\qquad\text{for every }\
 n\ge\left\lceil\frac{4DR\log(2p)+3\sqrt R}{\log(5/4)}\right\rceil
 \tag{12}
$$

for large $R$. This is a stage bound. It does not bound the resources required to compute all the readings.

## 6. One ordinary rational rank measuring unrestricted density

This section is independent of the height and degree bounds in §§2–5. It strengthens the pooled rank inequality in §5 of the previous positive-density note by keeping different shifts separate with distinct poles.

### 6.1. Separate the sites

For each coordinate, $r\mapsto Z_{r,i}$ is strictly monotone. After removal of the constant term its series has terms of one sign, and every nonzero term decreases strictly in absolute value. Also $|Z_{r,i}|\le U$ for a fixed integer $U$, for example $U=2\max_i(m_i!)$ by $(\log n)^m\le m!n$. Choose $B=2U+1$ and put

$$
 x_{r,i}=Bi+Z_{r,i},\qquad
 V_{r,i}(T)=(T-x_{r,i})^{-1}.
$$

All $x_{r,i}$ are positive and pairwise distinct, even if the unshifted pattern overlaps its translates. The rational translation preserves algebraic independence at each site.

For $d\ge1$ put $B_d=\binom{s+d}{s}$. Consider the list

$$
 \mathcal F=\{1\}\ \cup\
 \{V_r(T)^\alpha:1\le r\le N,\ 1\le|\alpha|\le d\}.
$$

Write $h$ for its rank over $\mathbb Q(T)$ in $\mathbb R(T)$. We claim

$$
 1+g_I(N)(B_d-1)\ \le h\ \le
 1+g_I(N)(B_d-1)+O_{I,N}(d^{s-1}). \tag{13}
$$

For the lower bound clear rational-function coefficients in a putative dependence, leaving polynomials $A_{r,\alpha}(T)\in\mathbb Q[T]$. Suppose a nonconstant column at a good site $r$ participates. Pick a coordinate $i$ with positive maximal pole order $l$ among the participating terms at that site. At $T=x_{r,i}$ all other sites are regular. The coefficient of the pole of order $l$ is

$$
 \sum_{\alpha_i=l} A_{r,\alpha}(x_{r,i})
              \prod_{j\ne i}(x_{r,i}-x_{r,j})^{-\alpha_j}.
$$

This cannot vanish. The variables $x_{r,i}$ and $x_{r,i}-x_{r,j}$ for $j\ne i$ are algebraically independent by an invertible rational change of coordinates. The terms form a nonzero Laurent polynomial in these variables, since the exponents on the differences distinguish the summands. This excludes every nonconstant column at every good site from any dependence.

For a bad site take a nonzero rational relation $Q(x_r)=0$. Substitute $X_i=T-1/W_i$ into $Q$ and clear the monomial denominators. The resulting polynomial over $\mathbb Q(T)$ is nonzero by invertibility of the substitution and vanishes at $V_r$. If its degree is $e$, multiplication by it supplies $B_{d-e}$ independent relations for $d\ge e$. The rank from this site is therefore at most $B_d-B_{d-e}=O_r(d^{s-1})$. Summing over the fixed finite prefix proves (13).

### 6.2. Remove the indeterminate by a prescribed rational grid

Put $L=sNd$ and $m=dL$. Form the single list of real vectors

$$
 \left(t^j f(t)\right)_{t=-1,-2,\ldots,-(m+L)},
 \qquad f\in\mathcal F,\qquad 0\le j<m ,
$$

and let $R_{N,d}$ be their rank **over $\mathbb Q$**. No generic choice of a center is involved. Then

$$
 mh\ \le R_{N,d}\le (m+L)h . \tag{14}
$$

Indeed multiply each grid row by the nonzero quantity
$\Delta(t)=\prod_{r\le N,i\le s}(t-x_{r,i})^d$.
This is one injective rational-linear operation on the vector space of real grid vectors. The transformed vectors are evaluations of $T^j\Delta(T)f(T)$ of degree less than $m+L$. Interpolation at the $m+L$ distinct points preserves their rational rank. Taking $h$ independent functions over $\mathbb Q(T)$ supplies $mh$ independent columns by grouping the polynomial multiples, giving the lower bound.

For the upper bound expand the real coefficients of the polynomials $\Delta f$ in a finite rational basis of their joint coefficient span. This produces vectors of rational polynomials whose rank over $\mathbb Q(T)$ is $h$, because a rationally independent list of real constants stays independent over $\mathbb Q(T)$ by coefficient comparison. Project onto $h$ coordinate rows forming a rank minor. The projection is injective on their rational-function span and hence on all the multiplied columns. Each projected coordinate is a polynomial of degree less than $m+L$, proving the upper bound.

Combining (13)–(14), for each fixed $N$ we obtain

$$
 \boxed{g_I(N)=
 \inf_{d\ge1}\frac{R_{N,d}-m}{m(B_d-1)}
 =\lim_{d\to\infty}\frac{R_{N,d}-m}{m(B_d-1)}.} \tag{15}
$$

The normalized quantity is bounded below by $g_I(N)$ at every degree. Its excess tends to zero since $L/m=1/d$. Monotonicity is not needed.

### 6.3. The remaining estimate

Consequently (P) is equivalent to the following single estimate, for some $\delta_I>0$ and all sufficiently large $N$,

$$
 \boxed{R_{N,d}\ge m\,[1+\delta_I N(B_d-1)]
 \quad\text{for arbitrarily large }d\text{ at this fixed }N.} \tag{16}
$$

One may equivalently demand it at every degree. This condition permits arbitrary rational coefficients, singular relations and dependence between sites. The required rank is rational. Real matrix rank would measure a different quantity.

After multiplication by $\Delta(t)$ every entry of the list in §6.2 is a rational polynomial in the actual shifted jets. The [exact centered trace](https://github.com/randogelist/attack-on-stokes/blob/a4f8c9c8eb8955ba45bf17e37a307bed1b13e839/secondgen/PreLean/Spine/Admission/PAHVRBRExact.lean) is rational-linear in that polynomial. By [brTrace_summable_iff](https://github.com/randogelist/attack-on-stokes/blob/a4f8c9c8eb8955ba45bf17e37a307bed1b13e839/secondgen/PreLean/Spine/Admission/PAHVRBRSummable.lean#L60-L67), replacing each entry by its trace class modulo absolutely summable sequences preserves every rational column relation on the grid. This realizes (16) with a single strictly increasing schedule, for example $k(n)=n$. No CX_BR or automorphic GRH hypothesis is needed to identify the rank.

**Open arithmetic issue.** Equation (10) limits small values for many moving integer tests. It does not bound the height of a shortest witness to a rational dependence among the columns of (16). Nor does a single growing cutoff justify the infimum in (15). For example one can approximate each jet coordinate at site $r$ by a rational within $e^{-r^3}$. For the bounded polynomials in (1), the change of evaluation at $R\le r<2R$ is at most

$$
 s\binom{s+D}s e^{\sqrt R}D(U+1)^D e^{-R^3},
$$

by the mean value theorem. This is negligible relative to $(2p)^{-2Dr}$, so half the margin persists outside the same exceptional set while every approximating tuple is dependent. These approximations do not have the same Dirichlet series. They isolate why (1) alone does not force a rational rank lower bound.

## 7. An explicit degree exponent using integer divisibility

**CORRECTION:** The large exponent in the logarithmic spacing estimate (3) can be avoided for the interval $[R,2R)$. The proof below needs only the triangular coordinates (2), the elementary bound (4) and rational linear algebra. It gives the explicit exponent

$$
 \Gamma=(3b+2)s+\frac{b(b+1)}2+3b+1,\qquad
 \boxed{\gamma_I=\frac1{4\Gamma+1}}. \tag{17}
$$

In particular $\Gamma=26$ for $(\zeta(2r+3),\zeta'(2r+3))$. Taking $D=\lfloor R^{1/105}\rfloor$ and height at most $e^{\sqrt R}$ gives (1) with $O_I(R^{3/4})$ exceptions. The bound is asymptotic. These exponents are small and no practical threshold for $R$ is asserted.

### 7.1. Isolating one block of a rational row

Fix $0\le d\le b$, $L\ge1$, $u=L+1$, a positive integer $m$ and $A\ge1$. Use the first $d$ primes and the box of indices $\alpha\in\{0,\ldots,L\}^d$, so $n_\alpha=\prod_{j=1}^d p_j^{\alpha_j}$. On an arbitrary subset $S$ of the integers $R\le r<2R$ choose rows $a_r\in\mathbb Z^m$, $\|a_r\|_\infty\le A$. Define

$$
 w_r=(n_\alpha^{-2r}a_r)_\alpha.
$$

Write $w_{r,\alpha}$ for this row with every block except $\alpha$ set to zero. Call $r$ separable in $S$ if every $w_{r,\alpha}$ belongs to the rational span of all $w_{r'}$, $r'\in S$. This definition concerns linear algebra of the integer tests, independently of zeta.

Let $F_d$ be the maximum possible number of nonseparable shifts, over all $S$ and rows with these parameters, and put $\ell=\log(2m u^b A)$. We claim

$$
 F_0=0,\qquad
 F_d\ll_I m^{3d}u^{d(d+1)/2+2d-1}
         (1+\log R)^{d-1}\ell
 \qquad(1\le d\le b).
 \tag{18}
$$

We first record a bound for a separable shift in a set of diameter at most $W$. Write $v=m u^d$. We can express its individual block row as a rational combination of the rows using at most $v$ terms. The sum of the coefficient moduli is at most

$$
 \exp\big(C_I v(\ell+LW)\big).
 \tag{19}
$$

For any prime $q$ the $q$-adic orders of the coefficients are at least $-C_I v(\ell+LW)$. To prove both statements multiply the columns in each block by $n_\alpha^{2\max S}$. All entries of the rows and the desired block row are now integers bounded by $A\exp(C_I LW)$. Choose independent rows and an invertible minor on them. Cramer's rule gives the coefficients as ratios of integers bounded in absolute value by $v!(A\exp(C_I LW))^v$ with nonzero denominator. Undoing the column operations preserves the same coefficients. This proves (19) and the asserted divisibility bound. Empty sets require no estimate.

### 7.2. Counting failures by induction on the primes

For $d=0$ there is just one block. Suppose $d\ge1$ and let $q=p_d$. Write an index as $(\beta,i)$, where $i$ is the exponent of $q$ and $n_\beta$ uses the first $d-1$ primes. Take a matrix whose columns form a basis of the rational right kernel of the rows $w_r$. Write $Q_{i,\beta}$ for its $m$-row blocks. If the kernel is zero all shifts are separable. Otherwise

$$
 \sum_{i=0}^L q^{-2ir}\sum_\beta n_\beta^{-2r}a_r Q_{i,\beta}=0
 \qquad(r\in S). \tag{20}
$$

At a nonseparable shift some $a_r Q_{i,\beta}$ is nonzero, by orthogonality to the kernel.

For a vector of rational numbers let $\nu$ be the minimum exponent of $q$ among its nonzero entries, with $\nu(0)=+\infty$. Use

$$
 v_i(r)=\min_\beta \nu(a_r Q_{i,\beta}).
$$

For each $i$, the finite values of $v_i$ lie in at most $m$ intervals $[c,c+E]$ of width $E=1+\log_2(m!A^m)$. Indeed select the smallest uncovered value repeatedly. Among $m+1$ selected rows an earlier row must be a rational combination of later independent rows. The coefficients have $q$-orders at least $-\log_2(m!A^m)$ by Cramer's rule. The order of the earlier image is then strictly larger than its recorded value, since orders of sums are bounded below by the minimum order. This contradiction proves the assertion.

Each interval gives a line $c-2ix$. There are at most $S_0=mu$ lines. Assign each nonseparable $r$ to the line for an $i$ minimizing $v_i(r)-2ir$, using its own interval. Let the distance from $r$ to the nearest crossing of the assigned line with one of a different slope be capped at $R$, using $R$ if there is no crossing. Discard distances below

$$
 B_*=C_4 m u^{d-1}\ell,
$$

where $C_4$ is sufficiently large depending on $I$, so $B_*>E$. This discards $O_I(S_0^2 B_*)$ shifts. If $B_*>R$ the same bound follows simply from the length of the interval.

Group the rest by assigned line and dyadic distance $h\le\text{distance}<2h$, starting with $h=B_*$. At such a shift every other active group's line is at least $2h$ above the assigned line. The absolute difference is at least $2h$ by the different integer slopes, and a lower line would contradict minimality since $h>E$. As $n_\beta$ is a $q$-adic unit, (20) gives

$$
 \nu\left(\sum_\beta n_\beta^{-2r}a_r Q_{i,\beta}\right)\ge c+2h .
 \tag{21}
$$

The same inequality holds if the sum is zero.

For one line and one distance group the shifts lie in the union of $O(S_0)$ intervals of length $O(h)$ about its crossing points. When the capped distance $R$ lies in the group, one may instead take the entire original interval of length $R\le2h$. Partition into windows of diameter at most

$$
 W=h/(C_5 m u^d)
$$

using at most $O_I(S_0 m u^d)$ windows per line and distance group. This count also works for $W<1$, using singletons.

Fix one such window and restrict to the shifts in this group. If any of these shifts were separable for the rows using just the first $d-1$ primes on that subset, (19) in dimension $d-1$ would express each block with coefficient orders bounded below by

$$
 -C_I m u^{d-1}(\ell+LW)>-h.
$$

Choose $C_4,C_5$ large enough to get this strict inequality. Apply the combinations to (21) with the same $i$ and $c$ throughout the window. We obtain $\nu(n_\beta^{-2r}a_r Q_{i,\beta})\ge c+h$ for every $\beta$. This contradicts $v_i(r)\le c+E$, since the factors $n_\beta^{-2r}$ have order zero. Thus all shifts in this window are nonseparable in dimension $d-1$ on that subset. Their number is at most $F_{d-1}$.

Summation over windows, distance groups and assigned lines gives

$$
 F_d\ll_I S_0^2 m u^{d-1}\ell+
     S_0^2 m u^d(1+\log R) F_{d-1}.
$$

Starting with $F_0=0$ proves (18). This argument uses orders of rational numbers only. No independence of prime logarithms is used.

### 7.3. Apply the extraction to real zeta evaluations

Return to (5) with $L=\lceil D\log_2(2p)\rceil$, $u=L+1$, $m=\binom{s+L}{s}$ and $A=e^{t(1+L)}$. Suppose

$$
 m u^b\ell=o(R),\qquad \ell=\log(2m u^b A).
 \tag{22}
$$

For each bad shift $r\in[R,2R)$ choose one witness. Let $a_r$ be the vector of its first $m$ centered coefficients as in §4.3. Write $b_\alpha(a_r)=a_r v_\alpha$ for the real linear forms from §4.1, setting $v_\alpha=0$ in the rest of the box $0\le\alpha_j\le L$ where $|\alpha|>L$. Put

$$
 S_r=\sum_\alpha n_\alpha^{-2r} a_r v_\alpha,\qquad
 W_r=\max_\alpha n_\alpha^{-2r}|a_r v_\alpha|.
$$

Then $W_r>0$ and, for some constant $\xi>0$ depending only on the pattern,

$$
 |S_r|\le e^{-\xi R}W_r. \tag{23}
$$

For clarity, the main terms of (2) differ from the corresponding products by relative error $O_I(L\theta^r)$, with at most $u^b$ terms. Their combined error divided by $W_r$ is $O_I(u^b L\theta^R)$. In §4.2 the omitted tail divided by $W_r$ is bounded by $\exp(O_I(D(1+t))-2RD\log2)$. The permitted error in (6) divided by $W_r$ is at most $\exp(C_1D-2RD\log2)$. Condition (22) makes all three exponentially small in $R$.

Partition the interval into $O_I(m u^{b+1})$ windows of diameter at most $W=R/(C_6 m u^{b+1})$, with $C_6$ sufficiently large. In one window beginning at $B$, group its bad shifts according to

$$
 X_r=\max_\alpha n_\alpha^{-2B}|a_r v_\alpha|.
$$

The proof of (4) applies to any norm of a fixed linear image by the triangle inequality. Hence there are at most $m$ groups in which the ratios of the $X_r$ are at most $Q=2m\,m!\,A^m$. As $\log n_\alpha=O_I(L)$, within each group the $W_r$ have ratios at most $Q\exp(C_I LW)$.

If one shift in the group were separable using all $b$ primes, use (19) to isolate a maximizing block and apply the coefficient column with blocks $v_\alpha$. From (23) and the preceding ratio bound we would have

$$
 1\le \exp\big(C_I m u^b(\ell+LW)-\xi R\big)\ Q\exp(C_I LW).
$$

This is impossible for large $R$, since $\log Q=O(m\ell)$, (22) holds and $C_6$ can be chosen independently of $R$. All shifts in the group are therefore nonseparable. Counting windows and groups and using (18), their total number is

$$
 \begin{aligned}
 &\ll_I m^2 u^{b+1} F_b\\
 &\ll_I m^{3b+2}u^{b(b+1)/2+3b}
           (1+\log R)^{b-1}\ell\\
 &\ll_I D^\Gamma (1+\log R)^{b-1}(1+t).
 \end{aligned} \tag{24}
$$

For $D=\lfloor R^{1/(4\Gamma+1)}\rfloor$ and $t=2\sqrt R$, condition (22) is immediate from the powers of $R$. Since $\Gamma/(4\Gamma+1)<1/4$, (24) is $O_I(R^{3/4})$. This proves (1) with the explicit exponent (17), and (12) applies to this exponent too.

## 8. Uniformity in both degree and height for a limited number of monomials

There is a complementary way to restrict the tests. Let $k$ count the nonzero monomials of a polynomial in the **original** jet coordinates, and let its degree and coefficients be arbitrary. For every $k\ge1$ there is $C_I$ independent of $k$ such that

$$
 \boxed{\quad
 \sup_{\substack{0\ne P\in\mathbb C[X_1,\ldots,X_s]\\
                   \#\operatorname{supp}P\le k}}
 \#\{r\ge1:P(Z_r)=0\}\ \le\
 \exp\big(C_I k^2\log(k+1)\big).
 \quad} \tag{25}
$$

This is an exact-zero bound for one polynomial at a time. Consequently if $k_N=o(\sqrt{\log N/\log\log N})$, any list of up to $N^{1-\varepsilon}$ such polynomials, with $\varepsilon>0$ fixed, has at most $N^{1-\varepsilon+o(1)}$ shifts where some member vanishes in **any** interval of $N$ consecutive positive integers. The list, exponents and coefficients may be chosen afresh for each interval. The number of tests in the list is essential.

### 8.1. Reducing the exponents to bounded-degree polynomials in more derivatives

Write $z_i(x)=\zeta^{(m_i)}(2x+2k_i+3)$ for $x\ge0$. Every coordinate is real analytic and never zero, by the constant sign of its Dirichlet series. For distinct exponent rows $\alpha_j$ put $f_j=z^{\alpha_j}$, $B=\prod_i z_i$, and

$$
 L_j=\sum_i\alpha_{j,i}z_i'\prod_{l\ne i}z_l,\qquad
 H_{0j}=1,\qquad H_{a+1,j}=B H_{aj}'+(L_j-aB')H_{aj}.
$$

Direct differentiation gives $f_j^{(a)}=f_j H_{aj}/B^a$. Each $H_{aj}$ is a polynomial of degree at most $as$ in the coordinates and their derivatives through order $a$. Thus the Wronskian of the first $h$ monomials equals

$$
 \frac{\prod_{j=1}^h f_j}{B^{h(h-1)/2}}\,
 \det(H_{aj})_{0\le a<h,\ 1\le j\le h}.
$$

Its determinant factor is a polynomial of degree at most $D_*=sh(h-1)/2$ in the jet labels obtained by adding up to $h-1$ derivatives. Indeed $z_i^{(a)}=2^a\zeta^{(m_i+a)}(2x+2k_i+3)$. Coincident labels are identified.

This determinant does not vanish identically. The distinct monomials are linearly independent as analytic functions by the fixed-polynomial nonvanishing theorem on the integer shifts. Independent analytic functions have a nonzero Wronskian as a function. For a direct proof, change basis at an interior point by successively eliminating lowest Taylor coefficients, giving distinct leading orders. The first Wronskian coefficient is a nonzero multiple of the Vandermonde of these orders, using the falling factorials as the polynomial basis. In particular the determinant polynomial in the enlarged jet list is nonzero. Scaling its coefficients to Euclidean norm one preserves its zeros.

### 8.2. A real zero bound from one Dirichlet coefficient

Let $A(x)=\sum_{n\ge1}a_n n^{-2x}$ be real, with $\sum|a_n|\le U_*$ and $|a_j|\ge\beta>0$ for some $j\le K$. Put $L=2K$. For $x\ge C(L+\log(2U_*/\beta))$, with an absolute constant $C$, there are at most $L-1$ distinct real zeros of $A$ in that half-line.

Apply $\prod_{1\le m\le L,\ m\ne j}(\partial_x+2\log m)$. All derivatives may be taken termwise there. Divide by $j^{-2x}\prod_{m\ne j,\ m\le L}2\log(m/j)$ to leave $a_j$ and a tail. For $n>L$,

$$
 \prod_{m\ne j,\ m\le L}|\log(m/j)|
 \ge\frac{(j-1)!(L-j)!}{L^{L-1}}\ge e^{-C_1L},
 \qquad
 \prod_{m\ne j,\ m\le L}\log(n/m)\le\frac{n^L}{L!}.
$$

The last inequality uses $\log(n/m)\le n/m$ and the omitted factor $n/j\ge1$ in the product of those bounds. The tail is at most
$U_* e^{C_2 L}\sup_{n>L}(n/L)^L(j/n)^{2x}\le U_* e^{C_2 L}4^{-x}$ for $2x\ge L$. It is smaller than $\beta$ at the stated threshold. Each operator is a derivative after multiplication by a positive exponential and division by that same exponential. Rolle's theorem loses at most one zero at each step, proving the bound.

### 8.3. Constants as the number of terms grows

For $2\le h\le k$, pad the enlarged labels down to order zero at each offset. The size $b_*$ is $O_I(k)$ and the largest offset $k_*$ is bounded in terms of $I$. Let $p_*=p_{b_*}$. The one-block coefficient bound in [OZDI_pos.md, §2](OZDI_pos.md) applies to the normalized determinant polynomial from §8.1 with

$$
 K=p_*^{D_*},\quad M_*=\binom{b_*+D_*}{b_*},\quad
 U_*=M_* U^{D_*},\quad
 \beta=M_*^{-1}(\rho/2)^{D_*},
 \qquad
 \rho=(4L_0^2 U)^{-1}.
$$

Here $U\ge1$ bounds each coordinate's absolute Dirichlet coefficient sum, and $L_0\ge1$ bounds the maximum absolute row sum of the inverse of the padded prime matrix.

For clarity, that coefficient bound follows by retaining just the first $b_*$ prime factors as independent formal variables, so the resulting series have constant vector $c$, invertible linear matrix $A$ and higher part $B_2$. In degree $\le D_*$ and the norm $\sum |a_\alpha|\rho^{|\alpha|}$, iterate $\phi\mapsto A^{-1}(y-B_2(\phi))$ from zero. Each iterate has component norms at most $1/(2L_0U)$ since $L_0(\rho+U/(2L_0U)^2)=1/(2L_0U)$. Differences gain a degree per step, yielding the truncated inverse. The low coefficients before inversion are Dirichlet coefficients at integers $\le p_*^{D_*}$. If their maximum is $\Delta$, substitution gives the centered polynomial norm at most $M_*\Delta$. Undoing the translation costs at most $(2/\rho)^{D_*}$, while the original coefficient norm is at least one. Hence $\Delta\ge\beta$.

It remains to check growth of the inverse matrix. Multiply column $j$ by $p_j^{2k_*+3}$ and remove the derivative signs. The scaled rows are $x_j^m e^{\lambda x_j}$ with $x_j=\log p_j$ and $\lambda=2(k_*-k_i)$ a nonnegative integer. At each rate all orders from zero to its maximum occur. The absolute determinant of this scaled matrix is at least

$$
 \frac{\prod_{j<l}(x_l-x_j)}{\prod_{j=0}^{b_*-1}j!}
 \ge \frac{p_*^{-b_*(b_*-1)/2}}{\prod_{j=0}^{b_*-1}j!}.
$$

Indeed first use strictly increasing nonnegative distinct rates. Expand the exponentials by Taylor polynomials and apply Cauchy–Binet. All terms are nonnegative by the generalized Vandermonde sign for increasing arguments and increasing integer powers, with zero allowed by continuity. The powers $0,\ldots,b_*-1$ give the product of the rate and argument Vandermondes divided by the factorial product. Pass to the series limit. Divide by the within-group rate Vandermondes and coalesce the rates in each group. Taylor expansion gives the rows of derivatives divided by $m!$. Cross-group rate differences are at least one and restoring the factorials costs no loss. The argument gaps satisfy $\log(p_l/p_j)\ge1/p_*$ for $l>j$.

The classical estimate $p_n=O(n\log(2n))$, the displayed determinant bound, and Cramer's rule now give $\log L_0=O_I(k^2\log(k+1))$ including the column scalings. Also $\log U=O_I(k\log(k+1))$ by $(\log n)^m\le m!n$. Hence $\log(2U_*/\beta)$ is bounded by a polynomial in $k$, and $K\le\exp(O_I(k^2\log(k+1)))$.

### 8.4. Counting zeros of the original polynomial

By §§8.2–8.3 there is a common starting point of size at most $\exp(O_I(k^2\log(k+1)))$ beyond which the union of the zeros of the $k$ leading Wronskians has at most that many points. The first Wronskian is just a nonzero monomial. On each complementary interval every nontrivial real combination of the monomials has at most $k-1$ zeros. To see this, divide by the first function and differentiate. For each initial segment of length $h$, the Wronskian of the $h-1$ new functions $(f_j/f_1)'$ is the old Wronskian divided by $f_1^h$, by the product rule and expansion along the constant first column. Induction and Rolle's theorem give the bound. A nontrivial complex combination is handled by a nonzero real or imaginary part. Count also the Wronskian zeros themselves and the integer prefix. This proves (25).

The bound (25) lets the degree and height increase arbitrarily for tests of controlled support. A product of independent witnesses chosen at different dependent sites can have a very large number of terms. Therefore (25) does not by itself control $M_I(N)$ in (P).

## 9. Moving witnesses governed by a recurrence

One can allow the coefficients of a sparse test to move even without a height bound. This gives a sufficient structural condition directly on possible witnesses for (P).

Fix $k,a\ge1$. Choose $k$ distinct monomials $X^{\alpha_j}$ of any degrees. Let

$$
 P_r(X)=\sum_{j=1}^k c_{r,j}X^{\alpha_j},\qquad
 c_r=A_0 T^{r-1}u
$$

with any fixed complex matrices $A_0$ of size $k\times a$ and $T$ of size $a\times a$, and $u\in\mathbb C^a$. This includes a common scalar recurrence of order $a$ for all coefficient sequences, by taking a companion matrix with the required initial data in the rows of $A_0$. Then

$$
 \boxed{\#\{1\le r\le N:P_r\ne0,\ P_r(Z_r)=0\}\ll_{I,k,a} N^{1-1/a}.}
 \tag{26}
$$

The implied constant is independent of the matrices, coefficients, exponents and $N$. The condition $P_r\ne0$ excludes a row of all zero coefficients. For $a=1$ the nonzero tests are proportional to a fixed polynomial and (25) suffices.

### 9.1. Uniformity for finitely many offsets

For the proof assume $a\ge2$. Consider $a$ copies of the pattern at disjoint translates by $0=h_1<\cdots<h_a\le H$. For any fixed number $k'$ of monomials, the argument of §8 gives a constant $C=C(I,k',a)$ such that any nonzero polynomial with at most $k'$ terms in the union of those labels has at most $C$ real zeros in $x\ge C(1+H)$.

Indeed the enlarged number of labels, the derivative orders after Wronskian reduction, the number of primes and the degree $D_*$ are bounded independently of $H$. In the prime determinant estimate the loss from undoing the column scaling is at worst $\exp(-C'(1+H))$, while entries of the original matrix remain bounded. The cross-group differences of the integer rates are still at least one. Thus $\log L_0=O(1+H)$, $\log(2U_*/\beta)=O(1+H)$ and $K=O(1)$. The real zero bound and the partition in §8.4 give the assertion. Polynomials ignoring some of the labels are allowed.

### 9.2. A determinant for a pattern of bad shifts

Take $a$ bad shifts $r+h_i$ with fixed gaps as above. Write $u_r=T^{r-1}u$ and $A_i=A_0T^{h_i}$. Let $V_i$ be the row span of $A_i$ in $\mathbb C^a$. Each $V_i$ is nonzero because $A_i u_r\ne0$. Let $S$ be a minimal nonempty subset for which $\dim\sum_{i\in S}V_i\le|S|$. It exists since there are $a$ matrices and the ambient dimension is $a$. Minimality and nonzero spaces imply equality and $\dim\sum_{i\in J}V_i\ge|J|$ for every $J\subseteq S$.

One can choose one independent vector from each space indexed by $S$. To prove it, induct on the number of spaces. If some proper nonempty subfamily attains equality, first choose independent vectors there. Quotient by their span and use the same dimension inequalities for the remaining spaces. Otherwise choose a nonzero vector in one space and quotient by its line. Strictness of all the proper inequalities gives the induction hypothesis for the others. Expanding a nonzero minor multilinearly in the chosen vectors shows that actual rows of the respective matrices may be used.

Consider now the formal rows

$$
 (X_i^{\alpha_1},\ldots,X_i^{\alpha_k})A_i,\qquad i\in S,
$$

where $X_i$ denotes the variables of the $i$-th copy. Some $|S|$-column minor is a nonzero polynomial. In its expansion the independent rows just chosen give a nonzero coefficient, and distinct choices give distinct monomials because the copies are disjoint. The minor has at most $k^{|S|}$ terms by row multilinearity. If it stayed nonzero after evaluation, the evaluated rows would span $\sum_{i\in S}V_i$, but each evaluated row kills $u_r$ by the assumed zeros. This would give $A_i u_r=0$ for every $i\in S$, a contradiction. Thus every such bad start is a zero of a single nonzero polynomial fixed by the gap vector and the matrices. If some $V_i$ is zero there are no such starts.

### 9.3. Count the gap vectors

In $[R,2R)$ use a bounded number of consecutive subintervals of diameter at most $R/(2C)$, with $C\ge1$ from §9.1 for $k'=k^a$. For large $R$, any gap vector in one subinterval satisfies $R\ge C(1+H)$ with $H$ its largest gap. In a subinterval containing $B$ bad shifts select at least $B/(w+1)$ with successive gaps greater than $w=\max_i k_i-\min_i k_i$, by taking a largest residue class modulo $w+1$. The corresponding patterns are disjoint.

There are $O_a(R^{a-1})$ gap vectors for $a$ selected shifts. By §§9.1–9.2 each has at most $C$ starting points. Counting the $a$-subsets gives $B=O_{I,k,a}(R^{1-1/a})$, also when fewer than $a$ shifts are selected. Sum over the bounded number of subintervals and then over dyadic intervals to obtain (26).

For a concrete consequence, any $o(\sqrt N)$ lists of the form

$$
 P_r(X)=\lambda^r P(X)+\mu^r Q(X)
$$

with arbitrary complex $\lambda,\mu$ and a fixed bound on the number of terms in $P,Q$ together account for only $o(N)$ shifts via nonzero relations. The lists may be chosen anew for the prefix $[1,N]$. There is no degree or height restriction. Conversely if at least $\eta N$ sites are dependent and one tries to cover them by order-$a$ witnesses of fixed support size, at least $c_{I,k,a}\eta N^{1/a}$ such laws are needed. This is a restriction on how a putative counterexample can choose its relations.

## 10. Evidence and next formal steps

| Item | Scope |
|---|---|
| [Core Lean receipt](https://github.com/randogelist/test/actions/runs/50429555849/job/155599406031) | Fixed finite test families. |
| [Principal AHVRPNT receipt](https://github.com/randogelist/test/actions/runs/50426276686/job/155588589252) | Includes the exact summability criterion and the fixed-polynomial finite reading. |
| Equations (4), (9)–(10) | Paper argument. The elementary magnitude lemma and interval count can be formalized separately from the prime-logarithm bound. |
| Equations (13)–(15) | Paper reduction. The finite interpolation inequality (14) only needs linear algebra and polynomial evaluation. |
| Equations (17)–(24) | Alternative paper proof of the power range by divisibility and separation of row blocks. |
| Equations (25)–(26) | Paper estimates uniform in degree and coefficient height, with restrictions on the number of monomials and how their coefficients vary. |
| Equation (16) | Open. This is where a uniform arithmetic lower bound is needed. |

The [sample-count equivalence](../OZDI_NONFULL_DENSITY_EQUIVALENCE/README.md) gives another formulation of the same density question. The list in §6 gives one ordinary rank at each $(N,d)$ with a deterministic grid and an exact limiting count. The current estimates do not require CX_BR or CX_AutomorphicGRH. They also do not show that arbitrary algebraic relations can be represented by the restricted witnesses above.
