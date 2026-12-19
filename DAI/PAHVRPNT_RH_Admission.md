# PAHVRPNT · RH-type admission and the second Li coefficient

*19 December 2026 · B-Tier derivations for the P-functional and AHVRPNT*

[Arbitrary shifts](PAHVRPNT_Arbitrary_Shifts.md) · [Multiplicity](PAHVRPNT_Multiplicity.md) · [Subexponential growth](PAHVRPNT_Subexponential_Growth.md) · **RH-type admission**

[Section 69 of the B-Tier register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6072) records the dependencies and open obligations. The results here are on paper. The universal sign condition remains open, and these derivations have no Lean verification.

Let $Z_{k,m}=\zeta^{(m)}(2k+3)$ for $k,m\ge0$. Write OZDI for algebraic independence of this whole family over $\mathbb Q$. For each nonconstant rational polynomial $P$ of finite support, set $d=\deg P,\ D=4d$ and $h=\operatorname{ord}_Z P$. The order is the least degree of a nonzero homogeneous part of $P(Z+X)$, including degree zero.

The construction below gives real polynomials $\Xi_{P,N}(s)=\Xi_{P,N}(1-s)$ of eventual degree $D$. Section 5 gives a separate finite rational construction with the same eventual zero counts and limiting sign. For each fixed $P$, all sufficiently large $N$ satisfy

$$
 \boxed{\#\{\rho:\Xi_{P,N}(\rho)=0,\ \Re\rho>1/2\}=h.}
$$

Zeros are counted with multiplicity. There are also $h$ reflected left-hand zeros and $D-2h$ simple critical-line zeros. The second Li coefficient satisfies

$$
 \boxed{\lim_{N\to\infty}\lambda_2(\Xi_{P,N})=D-D^2h.}
$$

Thus a single sign tested along arbitrarily late cutoffs is enough. The open problem is to prove that sign for each nonconstant rational polynomial along an unbounded sequence of cutoffs that may depend on the polynomial. Classical RH concerns a different function.

## 1. Binomial moments and the symmetric polynomial

Fix the coordinate set $I$ of $P$. For $n\ge2,\ r\ge0$ put

$$
 a_n(k,m)=\Lambda(n)n^{-2k-3}(-\log n)^m,\qquad
 V_r=\sum_{n\ge2} a_n n^{-2r},\qquad
 M_P(2r)=\nabla P(Z)\cdot V_r .
$$

Here $\sum_n\|a_n\|<\infty$, since $I$ is finite and $\Lambda(n)\le\log n$. Define the binomial transform by

$$
 B_P(N)=\sum_{r=0}^{N}\binom Nr M_P(2r)
       =\sum_{n\ge2}(\nabla P(Z)\cdot a_n)(1+n^{-2})^N .
$$

### Cofinal witnesses and rational rank

Let $\mathcal I_Z=\{P\in\mathbb Q[X_{k,m}]:P(Z)=0\}$, with every polynomial of finite support. Enlarge the coordinate set when taking a product. For $P\in\mathcal I_Z$ and any rational polynomial $A$, the product rule gives

$$
 \nabla(AP)(Z)=A(Z)\nabla P(Z),\qquad
 M_{AP}(2r)=A(Z)M_P(2r).
$$

In particular $M_{X_{k,0}^aP}(2r)=Z_{k,0}^aM_P(2r)$. Whenever $M_P(2r)\ne0$, the ratio $M_{X_iP}(2r)/M_P(2r)$ recovers **any** jet $Z_i$. One irrational value supplies two rationally independent responses. One transcendental value supplies infinitely many through its powers. Cofinality lets us choose the witness beyond any prescribed finite support. Individual irrationality by itself gives no infinite-rank conclusion.

There is an unconditional source of unbounded rational rank. The Ball–Rivoal theorem gives infinite $\mathbb Q$-dimension for the span of $1,\zeta(3),\zeta(5),\ldots$. Removing any finite prefix leaves infinite dimension. Thus at each fixed $r$,

$$
 \mathcal V_r=\operatorname{span}_{\mathbb Q}\{M_P(2r):P\in\mathcal I_Z\},\qquad
 \dim_{\mathbb Q}\mathcal V_r\in\{0,\infty\}.
$$

Indeed, a single nonzero response multiplies the whole odd-zeta span injectively into $\mathcal V_r$. Under dependence take a nonzero relation of least degree. Its gradient is nonzero by the degree drop under a partial derivative. As shown below, its response is nonzero for every sufficiently late shift. Hence OZDI is equivalent to finite rational dimension of $\mathcal V_r$ for arbitrarily large $r$. The quantifier runs over the full relation ideal at a common shift. A complex dimension bound would not supply this arithmetic upper bound.

### Exact growth and poles

Set $b_n=\nabla P(Z)\cdot a_n$. For any polynomial with nonzero gradient, the spanning argument in §2 supplies the first $q\ge2$ with $b_q\ne0$. This is a prime power. Absolute summability gives

$$
 \begin{aligned}
 M_P(2r)&=b_q q^{-2r}+O_P((q+1)^{-2r}),\\
 B_P(N)&=b_q(1+q^{-2})^N+O_P((1+(q+1)^{-2})^N).
 \end{aligned}
$$

For each fixed polynomial, binomial inversion expresses $M_P(2r)$ as $\sum_{j=0}^r(-1)^{r-j}\binom rj B_P(j)$. This preserves the rational span of each finite prefix of measurements. The exponential rate below concerns their magnitudes.

$$
 \lim_{N\to\infty}\frac{\log(1+|B_P(N)|)}N
 =\begin{cases}
 0&\text{if }\nabla P(Z)=0,\\
 \log(1+q^{-2})&\text{otherwise.}
 \end{cases}
$$

For $|z|<4/5$, absolute convergence permits summing the geometric series,

$$
 \mathcal B_P(z)=\sum_{N\ge0}B_P(N)z^N
     =\sum_{n\ge2}\frac{b_n}{1-(1+n^{-2})z}.
$$

On compact subsets of the open unit disk away from the listed poles, the denominators are bounded away from zero for all sufficiently large $n$, since they converge uniformly to $1-z$. The finite remaining denominators have distinct zeros. Every $b_n\ne0$ therefore gives a genuine simple pole at $n^2/(n^2+1)$, with residue $-b_n/(1+n^{-2})$.

It follows that each of the following universal tests is equivalent to OZDI.

- For every $P\in\mathcal I_Z$, the displayed logarithmic growth rate is zero. A relation-dependent unbounded subsequence suffices.
- For every $P\in\mathcal I_Z$, the germ $\mathcal B_P$ is holomorphic throughout the open unit disk.

If the jets are independent, every relation is the zero polynomial. Conversely, a least-degree nonzero relation would have positive growth rate and an interior pole. These arguments use no RH assumption. The [earlier scalar growth test](PAHVRPNT_Subexponential_Growth.md) uses a capped enumeration of polynomials. Here the transform acts separately on the shifts of one polynomial.

### Symmetric completion

Choose $\delta_N=2^{-N}$. Use a binomial average of the polynomial evaluations **before** linearizing in the displacement,

$$
 F_N(w)=2^{-N}\sum_{r=0}^N\binom Nr
 P\bigl(Z+\delta_N(1+Dw)V_r\bigr).
 \tag{1}
$$

The first-degree Taylor contribution is exactly $4^{-N}(1+Dw)B_P(N)$. Higher-degree terms will detect relations with zero gradient as well. Define

$$
 Q_N(w)=F_N(w)+w^D F_N(1/w),\qquad
 \Xi_{P,N}(s)=s^D Q_N\left(\frac{s-1}{s}\right).
 \tag{2}
$$

Both expressions are interpreted after polynomial expansion. Since $D$ is even and $Q_N(w)=w^DQ_N(1/w)$, one has $\Xi_{P,N}(1-s)=\Xi_{P,N}(s)$. Under $w=(s-1)/s$, the open unit disk corresponds to $\Re s>1/2$, and the circle corresponds to the critical line, with $w=1$ mapped to infinity. The scale $D=4d$ leaves a gap between the low and reversed coefficients and gives the strict inequalities in §3.

## 2. The normalized limit

Write $P(Z+X)=\sum_{j=h}^d T_j(X,\ldots,X)$ with symmetric multilinear forms, using the constant convention for $j=0$. We claim

$$
 \frac{F_N(w)}{F_N(0)}\ \longrightarrow\ (1+Dw)^h
 \tag{3}
$$

coefficientwise, hence uniformly on each compact set with all fixed derivatives. In particular $F_N(0)\ne0$ eventually.

For $h=0$ this follows from boundedness of $V_r$ and $P(Z)\ne0$. Suppose $h\ge1$. Expand

$$
 T_h(V_r,\ldots,V_r)=\sum_{n\ge2}c_n n^{-2r},
 \qquad
 c_n=\sum_{\substack{n_1\cdots n_h=n\\n_i\ge2}}
 T_h(a_{n_1},\ldots,a_{n_h}).
$$

Absolute summability follows from $\|T_h\|(\sum_n\|a_n\|)^h<\infty$. Some $c_n$ is nonzero. Indeed, the prime vectors $a_p$ span the coordinate space. For any proposed nonzero annihilating covector, select the least active $k$ and then the largest active $m$ at that $k$. Division by $(\log p)p^{-2k-3}(-\log p)^m$ leaves a nonzero limit along the primes, a contradiction. Multilinearity now supplies primes $p_1,\ldots,p_h$ with $T_h(a_{p_1},\ldots,a_{p_h})\ne0$. For $n=\prod_i p_i$, every factorization into $h$ factors at least two is a permutation of this list by unique factorization. All contributions coincide by symmetry.

Let $q$ be the least index with $c_q\ne0$. For $h=1$ it is a prime power. At higher orders it may be a product of distinct primes. The scalar multiplying $(1+Dw)^h$ in (1) is

$$
 A_N=\delta_N^h\,2^{-N}\sum_n c_n(1+n^{-2})^N
     \sim c_q\,\delta_N^{h+1}(1+q^{-2})^N .
$$

For the asymptotic, bound the absolute tail after $q$ by $\sum_{n>q}|c_n|(1+(q+1)^{-2})^N$. Higher Taylor terms in (1) contribute $O_{P,K}(\delta_N^{h+1})$ uniformly on a compact set $K$. This is $o(|A_N|)$. The resulting ratio gives (3). The argument uses absolute convergence and the arithmetic prime vectors, with no zero hypothesis.

## 3. Counting the zeros

Write $f_N=F_N/F_N(0)$ and $f(w)=(1+Dw)^h$. The normalized reciprocal polynomial $Q_N/F_N(0)$ converges coefficientwise to

$$
 Q_\infty(w)=f(w)+w^{D-h}(w+D)^h.
$$

Since $Q_\infty(1)=2(1+D)^h\ne0$, the polynomial in $s$ has degree $D$ eventually. Since $F_N(0)\ne0$, neither $s=0$ nor $s=1$ is then a zero.

**Interior disk.** For $h\ge1$, on $|w+1/D|=1/D$ the first term has modulus one. The second has modulus at most

$$
 (2/D)^{D-h}(D+2/D)^h
 \le \left(\frac8{D^2}\left(1+\frac2{D^2}\right)\right)^h
 \le (9/16)^h<1 .
$$

Here $D\ge4h$ and $D\ge4$. By (3) and Rouché's theorem there are exactly $h$ roots of $Q_N$ inside this disk for all large $N$. Under $s=1/(1-w)$ their image lies in

$$
 \left|s-\frac{D+1}{D+2}\right|<\frac1{D+2},
 \qquad \frac23\le\frac{D}{D+2}<\Re s<1.
$$

Reciprocity supplies $h$ zeros in the reflected left-hand disk. In particular, if $h=1$ both zeros are real by conjugation symmetry.

**Unit circle.** For sufficiently large $N$, $f_N$ has no zeros on the circle and exactly $h$ zeros inside it, by (3). On $w=e^{i\theta}$ the ratio $R_N(w)=w^D f_N(1/w)/f_N(w)$ has modulus one since the coefficients are real. Its argument changes at the rate

$$
 D-2\Re\frac{w f'_N(w)}{f_N(w)}
 \ \longrightarrow\ D-2h\Re\frac{Dw}{1+Dw}
 \ \ge\ D-\frac{2hD}{D-1}>0
$$

uniformly. Its winding number is $D-2h$, since the argument of $f_N$ winds $h$ times. It crosses $-1$ exactly $D-2h$ times, all transversely. These are precisely the simple unit-circle roots of $Q_N$. Together with the two sets of $h$ roots counted above they exhaust the degree. This argument also covers $h=0$.

## 4. A single Li coefficient and the admission condition

For $\Xi=\Xi_{P,N}$ of degree $D$ and $\Xi(0)\ne0$, use the convention

$$
 \lambda_2(\Xi)=\sum_{\Xi(\rho)=0}
       \left[1-\left(1-\frac1\rho\right)^2\right].
$$

The quantities $1-1/\rho$ are the roots of $Q_N$. Their multiset is invariant under reciprocation. The logarithmic second derivative of $Q_N$ at zero is minus the sum of their inverse squares. The reversed term starts at degree at least $D-d=3d\ge3$, giving

$$
 \lambda_2(\Xi_{P,N})
 =D+\frac{F_N''(0)}{F_N(0)}
    -\left(\frac{F_N'(0)}{F_N(0)}\right)^2
 \ \longrightarrow\ D-D^2h.
 \tag{4}
$$

In particular the limit is positive for a nonrelation and negative for a relation. For a finite sign test without division put

$$
 L_{P,N}=D F_N(0)^2+F_N(0)F_N''(0)-F_N'(0)^2.
$$

For each fixed $P$, eventually $L_{P,N}=F_N(0)^2\lambda_2(\Xi_{P,N})$. The following statements are equivalent.

1. OZDI holds.
2. For every nonconstant rational $P$, all zeros of $\Xi_{P,N}$ lie on $\Re s=1/2$ for all sufficiently large $N$.
3. For every such $P$, arbitrarily large $N$ give a polynomial of degree $D$ with all its zeros on that line.
4. For every such $P$, arbitrarily large $N$ satisfy $L_{P,N}\ge0$.

Indeed, $h=0$ for every nonconstant rational $P$ is exactly OZDI. If any relation exists, (3)–(4) force both zero-location failure and strict negativity eventually for that fixed polynomial. A single Li coefficient suffices here because of the proved limit. This is a statement about this particular family of polynomials.

**Connection to the growth test.** A nonzero rational relation of least total degree has $h=1$. An occurring variable has a nonzero formal partial of smaller degree in characteristic zero, which cannot vanish at $Z$ by minimality. Then $A_N=4^{-N}B_P(N)$ and $|B_P(N)|^{1/N}\to1+q^{-2}>1$. Hence the four statements are also equivalent to subexponential growth of $B_P(N)$ for every rational relation. Under independence the only rational relation is the zero polynomial.

## 5. A version using only finite inputs

In (1) one may replace $Z,V_r$ simultaneously by **real** vectors $\widehat Z_N,\widehat V_{r,N}$ provided

$$
 \|\widehat Z_N-Z\|=O_I(4^{-N}),\qquad
 \sup_{N\ge2,\,0\le r\le N}\|\widehat V_{r,N}\|<\infty,\qquad
 2^{-N}\sum_{r=0}^N\binom Nr\|\widehat V_{r,N}-V_r\|=O_I(2^{-N}).
$$

To see stability, divide the displacement from $Z$ by $\delta_N$. The resulting vector is uniformly bounded on compact $w$-sets, and its binomial mean error is $O_{I,K}(\delta_N)$. Each homogeneous polynomial is Lipschitz on this bounded set. The averaged error at order $h\ge1$ is $O_{P,K}(\delta_N^{h+1})=o(|A_N|)$. For $h=0$ convergence to the nonzero constant is immediate. Therefore (3) and every subsequent zero and sign conclusion remain valid.

For the tangent, take the actual sum through $n=N$. Its mean error is bounded by

$$
 2^{-N}(1+(N+1)^{-2})^N\sum_{n>N}\|a_n\|=O_I(2^{-N}).
$$

For the base point, a simple finite choice truncates each jet Dirichlet series after $4^N$ terms, since $(\log n)^m n^{-2k-3}\ll_I n^{-2}$. A shorter choice takes the appropriate derivatives at $u=2k+3$ of

$$
 Z_L(u)=\frac{1}{1-2^{1-u}}\sum_{\ell=0}^{L-1}2^{-\ell-1}
       \sum_{j=0}^{\ell}(-1)^j\binom{\ell}{j}(j+1)^{-u},
 \qquad L=2N.
$$

Insert the Mellin integral of $(j+1)^{-u}$. The inner finite difference gives $e^{-x}(1-e^{-x})^\ell$ in the integral. The full weighted geometric sum is $e^{-x}/(1+e^{-x})$, the kernel for $(1-2^{1-u})\zeta(u)$, and its omitted tail is at most $2^{-L}e^{-x}$. On the closed disks of radius $1/2$ around the finitely many $2k+3$, the gamma and denominator factors are bounded away from zero. Cauchy's estimates give the required $O_I(2^{-L})$ error for each fixed jet.

One may additionally approximate the resulting finite base coordinates with rational errors at most $4^{-N}$, and the tangent coordinates with rational errors at most $2^{-N}$. This produces rational polynomials in (1)–(2) and an exact rational sign test. The tolerance concerns the final coordinate errors, so numerical cancellation in the Euler sums must be controlled. No effective threshold for the eventual sign is asserted.

## 6. Status and source trail

The proposed `CX_PAHVRPNT_RH` is item 3 in §4. Its quantifiers are ordered with the polynomial fixed before the unbounded choice of cutoff. The open step is to prove the sign in item 4 independently for every nonconstant rational polynomial at arbitrarily late cutoffs. The symmetry and the binomial formula hold in both cases. Classical RH or a bound on the untransformed RR coefficients gives no sign estimate here by the arguments above.

- K. Ball and T. Rivoal, *Irrationalité d'une infinité de valeurs de la fonction zêta aux entiers impairs*, Invent. Math. 146 (2001), 193–207. Only the rational-rank argument in §1 uses this input.
- [PAHVRPNT_Multiplicity.md](PAHVRPNT_Multiplicity.md) supplies the prime-product argument and the finite approximation idea. The binomial average, reciprocal polynomial and Li calculation above are additional on-paper steps.
- [PAHVRSeries.lean](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/secondgen/PreLean/Spine/Admission/PAHVRSeries.lean#L15-L38) gives the arithmetic moment response.
- [PAHVRRelation.lean](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/secondgen/PreLean/Spine/Admission/PAHVRRelation.lean#L46-L80) gives the minimal-relation argument.
- [PAHVRPNT.lean](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/secondgen/PreLean/Spine/Admission/PAHVRPNT.lean#L221-L267) gives the earlier moment criteria. Its [native work check](https://github.com/randogelist/test/actions/runs/50413272565/job/155544903129) covers that revision and target only.
- [PAHVRSubexponential.lean](https://github.com/randogelist/attack-on-stokes/blob/056b1eaff51a6275ebb3a60815ae358340c7ab90/secondgen/PreLean/Spine/Admission/PAHVRSubexponential.lean#L1-L28) defines a support-dependent normalization of an individual response. The binomial sum in §1 and the reciprocal polynomial in (2) are separate constructions.

---

[DAI overview](README.md) · [Unified register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) · [Taylor tests and Lean evidence](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt#L526)
