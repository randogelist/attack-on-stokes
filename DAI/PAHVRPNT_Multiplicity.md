# PAHVRPNT and the order of a polynomial relation

*19 December 2026 · Research notes on the P-functional and AHVRPNT*

[Arbitrary shifts](PAHVRPNT_Arbitrary_Shifts.md) · **Multiplicity** · [Subexponential growth](PAHVRPNT_Subexponential_Growth.md) · [RH-type admission](PAHVRPNT_RH_Admission.md)

The family of PAHVRPNT tangents determines the full order of vanishing of any fixed nonzero polynomial at the odd-zeta jets. Evaluate the polynomial at two step sizes along the same tangent. Their ratio tends to $1$ at a nonzero value, $2$ at a simple zero and $2^h$ at a zero of order $h$. The arithmetic proof below uses no spectral hypothesis. OZDI denotes algebraic independence of all the odd-zeta jets over $\mathbb Q$. Whether all nonzero rational polynomials give the first case remains open.

## 1. The link

Fix a nonempty finite support $I$ of pairs $i=(k,m)$ with $k,m\ge0$. For $r\ge1$ put

$$
s_i=2k+3,\qquad Z_i=\zeta^{(m)}(s_i),\qquad
 a_n(i)=\Lambda(n)n^{-s_i}(-\log n)^m,
$$

$$
V_r=\sum_{n\ge2}a_n n^{-2r},\qquad
 \varepsilon_r=(r+1)^{-2r},\qquad
 C_r(t)=P(Z+t\varepsilon_r V_r).
$$

Here $\Lambda$ is the von Mangoldt function. The tangent $V_r$ is exactly the conductor-one AHVR tangent at shift $2r$. Its pairing with the fixed gradient is

$$
M_P(2r)=\nabla P(Z)\cdot V_r,\qquad C_r'(0)=\varepsilon_r M_P(2r).
$$

The compiled diagonal criterion uses $\varepsilon_r$ as a tolerance. Here it serves as the size of a displacement.

**Theorem.** For any nonzero $P\in\mathbb C[X_i:i\in I]$, let $h=\operatorname{ord}_Z P$, the least degree of a nonzero homogeneous part of $P(Z+X)$. Then $C_r(1)\ne0$ for all sufficiently large $r$, and

$$
\boxed{\frac{C_r(t)}{C_r(1)}\longrightarrow t^h}
$$

locally uniformly in $t$, also after any fixed number of derivatives in $t$. In particular

$$
\boxed{\frac{C_r(2)}{C_r(1)}\longrightarrow 2^h,\qquad
 \frac{\varepsilon_r\nabla P(Z+\varepsilon_r V_r)\cdot V_r}{C_r(1)}
       \longrightarrow h.} \tag{1}
$$

The derivative in (1) uses the gradient at the displaced point. The original, fixed gradient suffices for a minimal rational relation.

## 2. Why a higher-order term survives

Write the polynomial exactly as

$$
P(Z+X)=\sum_{j=h}^{d}T_j(X,\ldots,X),\qquad
 B_j(r)=T_j(V_r,\ldots,V_r),
$$

where $d=\deg P$ and $T_j$ is symmetric $j$-linear, with the usual constant convention. The series $\sum_n\|a_n\|$ converges since $s_i\ge3$ and $\Lambda(n)\le\log n$. Thus every $B_j$ is bounded and has an absolutely convergent Dirichlet series in $2r$.

If $h=0$, take $q=1$ and $c=P(Z)$. Suppose $h\ge1$. The prime vectors $a_p$ span $\mathbb C^I$. Otherwise a nonzero covector $g$ would vanish on every prime vector. Take the smallest active $k$, then the largest active $m$ at that $k$. Divide $g\cdot a_p$ by $(\log p)p^{-2k-3}(-\log p)^m$. The quotient tends along primes to the chosen nonzero coefficient, a contradiction.

By multilinearity choose primes $p_1,\ldots,p_h$, allowing repetitions, with $T_h(a_{p_1},\ldots,a_{p_h})\ne0$. For $n=\prod_j p_j$, let $e_p$ be its prime exponents. The coefficient of $n^{-2r}$ in $B_h(r)$ is

$$
\frac{h!}{\prod_p e_p!}\,T_h(a_{p_1},\ldots,a_{p_h})\ne0.
$$

Indeed $n$ has exactly $h$ prime factors counted with multiplicity. Any ordered factorization into $h$ integers at least two must use exactly those primes. Symmetry gives identical contributions. No cancellation from groups containing a composite prime power is possible at this index.

Let $q$ be the least index with nonzero coefficient $c$ in $B_h$. Dominated convergence gives

$$
q^{2r} B_h(r)\longrightarrow c\ne0 .
$$

In particular the unscaled restriction $u\mapsto P(Z+uV_r)$ has order **exactly** $h$ at zero for every sufficiently large $r$.

For every fixed $T$, uniformly on $|t|\le T$,

$$
\varepsilon_r^{-h} C_r(t)
   = t^h B_h(r)+O_{P,I,T}(\varepsilon_r).
$$

The same bound for the remainder holds after any fixed $t$-derivative by the finite expansion. Since $\varepsilon_r q^{2r}\to0$, division by the expression at $t=1$ proves (1), with error $O_{P,I,T}((q/(r+1))^{2r})$ for fixed derivative order.

**An explicit bound on $q$.** Let $D=\sum_{k\text{ represented}}(1+\max\{m:(k,m)\in I\})$, and let $p_D$ be the $D$-th prime. The first $D$ prime vectors already span, so $q\le p_D^h$. To see this, a real dependence would give an exponential polynomial $\sum_k e^{-2kx}Q_k(x)$ with the indicated degree bounds vanishing at all $D$ distinct logarithms. A nonzero such function has at most $D-1$ distinct real zeros. Divide by the first exponential and differentiate one more time than the allowed degree of the first represented block. This removes that block and preserves the degree and nonvanishing of every other nonzero polynomial because the exponent differences are nonzero. Rolle's theorem and induction give the bound, starting with one polynomial. Take a nonzero real or imaginary component for a complex dependence.

## 3. What this says about admission

A nonzero rational relation of least total degree has $h=1$. In characteristic zero an occurring formal partial is nonzero and of lower degree, so it cannot vanish at $Z$. In that case $B_1(r)=M_P(2r)$, and

$$
P(Z+\varepsilon_r V_r)
   =\varepsilon_r M_P(2r)+O_P(\varepsilon_r^2)
   \sim\varepsilon_r M_P(2r).
$$

Thus a hypothetical minimal relation makes the two-step ratio tend to 2. A singular relation with $h\ge2$ has $M_P=0$ identically, but its ratio is at least 4 in the limit. For example, the complex polynomial $(X_{0,0}-\zeta(3))^2$ has ratio exactly 4. It is an illustration of multiplicity and provides no rational relation.

For any fixed positive integer $r$, define the jet derivation $D_0X_{k,m}=X_{k,m+1}$ and, on the polynomial ring localized at the value coordinates, the derivation

$$
\delta_r X_{k,m}=D_0^m\!\left(X_{k+r,1}/X_{k+r,0}\right).
$$

At $Z$, its value on each coordinate equals $-V_r(k,m)$. By the formal Leibniz rule the coefficient of $u^h$ in the formal flow of $P$ is

$$
\frac{(\delta_r^hP)(Z)}{h!}=(-1)^h B_h(r).
$$

Indeed the flow sends each coordinate to $Z_i-uV_r(i)+O(u^2)$. All terms of degree below $h$ in the translated polynomial vanish. Consequently a nonzero relation of order $h$ leaves the evaluation ideal at its $h$-th derivative for every sufficiently large shift. This connects the PAHVRPNT tangent to the one-shift ideal argument without assuming the flow preserves relations.

The quantifiers matter. Here the threshold for $r$ may depend on $P$. The [fixed-shift argument](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/DAI/PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L5463-L5562) instead uses stability of the **entire** ideal for a shift selected in advance. Neither argument establishes that stability from ordinary prime number estimates.

## 4. Evaluation by finite sums

Use any approximations with

$$
\widehat Z_r-Z=O_I(\varepsilon_r^2),\qquad
 \widehat V_r-V_r=O_I(\varepsilon_r).
$$

Then $\widehat C_r(t)=P(\widehat Z_r+t\varepsilon_r\widehat V_r)$ has the same normalized limits. Its argument is $Z+\varepsilon_r(tV_r+O_{I,T}(\varepsilon_r))$. Each homogeneous form changes by $O_{P,I,T}(\varepsilon_r)$ inside the scaled argument, so the proof after division by $\varepsilon_r^h$ is unchanged. For derivatives the same reasoning applies coefficient by coefficient.

One explicit construction uses the finite Mangoldt sum through $n=r$ for $\widehat V_r$. Its error is at most $(r+1)^{-2r}\sum_{n>r}\|a_n\|$. For the base point use the jets at $s_i$ of

$$
Z_L(s)=\frac{1}{1-2^{1-s}}\sum_{\ell=0}^{L-1}2^{-\ell-1}
       \sum_{j=0}^{\ell}(-1)^j\binom{\ell}{j}(j+1)^{-s},
 \qquad L=4r\lceil\log_2(r+1)\rceil .
$$

The error is $O_I(2^{-L})=O_I(\varepsilon_r^2)$. For a proof, insert the Mellin integral of $(j+1)^{-s}$ on fixed complex disks of radius $1/2$ around the $s_i$. The inner sum gives $e^{-u}(1-e^{-u})^\ell$ in the integral. The infinite weighted sum equals $e^{-u}/(1+e^{-u})$, the kernel for $(1-2^{1-s})\zeta(s)$. Its omitted part has absolute value at most $2^{-L}e^{-u}$. The gamma and denominator factors are bounded away from zero on these disks. Cauchy's estimates give the same order for each of the finitely many derivatives.

In exact arithmetic this yields the following equivalent condition with finite expressions at each $r$.

$$
\boxed{
 \mathrm{OZDI}\quad\Longleftrightarrow\quad
 \forall\,0\ne P\in\mathbb Q[X_i],\
 2|\widehat C_r(2)|<3|\widehat C_r(1)|
 \quad\text{for arbitrarily large integers }r.}
$$

All polynomials have finite support. The limiting magnitude is 1 when $P(Z)\ne0$, and at least 2 otherwise. The strict comparison is therefore eventually decisive for each polynomial. A single successful index gives no uniform stopping rule. Numerical evaluation would need error control because the binomial sums have significant cancellation.

## 5. Why prime support matters

The single-prime block used for linear gradient recovery cannot simply replace all primes in the argument for the tensor $T_h$. For coordinates at 3, 5 and 7 restrict the tangent to the powers of two. Put $x=2^{-2r}$ and $v_k=(\log 2)x/(2^{2k+3}-x)$. Then

$$
4v_1v_2-5v_0v_2+v_0v_1=0
$$

identically, since $4/v_0-5/v_1+1/v_2=0$. Thus linear separation can coexist with an exact quadratic relation on the tangent curve. The prime-product argument in Section 2 avoids this obstruction.

## 6. A finite single-prime version

**The obstruction has a constructive remedy.** With $d=\deg P$ and $b=|I|$, one can use just $b$ selected powers of two, at the price of possibly very large exponents. The sparse direction recovers multiplicity. Its linear response can differ from the full $M_P(2r)$.

Put $m_{\max}=\max_{(k,m)\in I}m$. Choose an integer $\ell\ge1$ with $B=2^\ell>d$ and $2(B-1)>\ell m_{\max}$. For $0\le j<b$ let

$$
e_j=B^j,\qquad w_j=a_{2^{e_j}},\qquad
 W_r=\sum_{j=0}^{b-1} w_j\,2^{-2r e_j}.
$$

This choice depends only on the support and a degree bound. All vectors are genuine von Mangoldt coefficient vectors.

**Independence of the selected rows.** Remove the nonzero row factors $(\log 2)\,2^{-3e_j}$ and column factors $(-\log 2)^m$. The matrix entries left are

$$
2^{c(j,k,m)},\qquad c(j,k,m)=\ell jm-2kB^j .
$$

Order the columns by increasing $k$ and, for equal $k$, decreasing $m$. If $j<j'$ and column $(k,m)$ precedes $(k',m')$, the difference between the aligned and reversed sums of exponents is

$$
\ell(j'-j)(m'-m)-2(k'-k)(B^{j'}-B^j)<0.
$$

For $k=k'$ this follows from $m>m'$. Otherwise use $B^{j'}-B^j\ge(j'-j)(B-1)$ and the choice of $\ell$. Removing inversions therefore strictly lowers the exponent of a determinant term. The diagonal is the unique minimum. After factoring out that power of two, the determinant is an odd integer, hence nonzero.

**Independence of the products up to degree $d$.** With $x=2^{-2r}$ the leading Taylor expression is

$$
T_h(W_r,\ldots,W_r)=
 T_h\!\left(\sum_j w_j x^{B^j},\ldots,\sum_j w_j x^{B^j}\right).
$$

Before the substitution $u_j=x^{B^j}$, this is a nonzero homogeneous polynomial in $u$ because the $w_j$ form a basis. After substitution the monomial $u^\alpha$ has exponent $\sum_j\alpha_j B^j$. Distinct multi-indices give distinct exponents by uniqueness of base-$B$ digits, since each $\alpha_j\le d<B$. Thus the first nonzero homogeneous term survives as a nonzero polynomial in $x$. Its least exponent $a$ satisfies $0\le a\le h B^{b-1}$, giving the leading index $q=2^a$. Equation (1) follows with $W_r$ in place of $V_r$ by the same scaling argument.

For the three value coordinates at 3, 5 and 7 and degree at most two, $B=4$ selects the integers $2,16,65536$. The six quadratic exponents are $2,5,8,17,20,32$, all distinct. The cost of the general construction can be high. It proves exact separation without an assertion of good numerical conditioning.

## Evidence

- [PAHVRPNT diagonal criterion](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/secondgen/PreLean/Spine/Admission/PAHVRPNT.lean#L249-L267) and [native build receipt](https://github.com/randogelist/test/actions/runs/50413272565/job/155544903129) cover the stated Lean module at revision 69bc57e6bd.
- [Minimal rational relation](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/secondgen/PreLean/Spine/Admission/PAHVRRelation.lean#L46-L80) and [arithmetic moment series](https://github.com/randogelist/attack-on-stokes/blob/69bc57e6bdf6066442c52b7c03d8c6d0ac205e30/secondgen/PreLean/Spine/Admission/PAHVRSeries.lean#L15-L38) give the interfaces used in the comparison.
- The [single-prime block source](https://github.com/randogelist/attack-on-stokes/blob/76412ab8fe648905a020a6e3a05aa024c136fd00/secondgen/PreLean/Spine/Admission/PAHVRPowerMoments.lean#L16-L74) concerns linear recovery. After the [earlier build](https://github.com/randogelist/test/actions/runs/50414093431/job/155547650568) stopped in `PAHVRPadding.lean`, [revision `76412ab8fe`](https://github.com/randogelist/attack-on-stokes/commit/76412ab8fe648905a020a6e3a05aa024c136fd00) passed the [native work check](https://github.com/randogelist/test/actions/runs/50414610319/job/155549443654) for `+PreLean.Spine.Admission.PAHVRPNT:leanArts`. This receipt covers the linear construction and exponential criterion at that revision. The degree-dependent nonlinear construction in Section 6 is separate.

The multiplicity formula, finite approximation argument, sparse single-prime construction and numerical criterion here are on paper. They have no Lean verification. The unsolved implication is the universal eventual inequality for rational polynomials.

---

[DAI overview](README.md) · [Unified register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) · [Taylor tests and Lean evidence](PAHVRPNT_GP_RR_TAYLOR_ORDERS_B-TIER.txt#L526)
