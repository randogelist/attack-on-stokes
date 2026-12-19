# Principal AHVR circle measure and finite shift transfer

**Target** · PNT_DAI_OZDI_CONDITIONAL_CLOSURE, principal character of conductor one

**Result** · The ordinary and Mangoldt response vectors on an explicit finite block determine one another. Each determines the evaluated gradient. A principal CharacterWitness supplies a circle formula for the Mangoldt vector and a recurrence for the ordinary vector. The finite separation theorem is independent of the witness.

**Evidence** · On-paper derivation. The accompanying PreLean modules cover the analytic recurrence and source adapter. The circle construction and finite separation below have no native verification. The implication from a numerical relation to a vanishing response is open.

## 1. Two matrices on the same explicit shifts

Let $I$ be a nonempty finite subset of $\mathbb N^2$, including the possibility $k=0$. For every represented $k$, set $M_k=\max\{m:(k,m)\in I\}$. Fill the missing derivative orders with zero coefficients, obtaining

$$
J=\{(k,m):k\in\operatorname{pr}_1 I,\ 0\le m\le M_k\},
\qquad d=|J|=\sum_k (M_k+1).
$$

Take **any** $d$ distinct positive integer shifts $a_1,\ldots,a_d$. In particular use $1,\ldots,d$. For a weight $b$ equal to $1$ or to the von Mangoldt function $\Lambda$, define

$$
V_b[j,(k,m)]=\sum_{n\ge1} b(n)(-\log n)^m n^{-2k-3-2a_j},
\qquad (k,m)\in J.
$$

Use the usual order-zero convention, including at $n=1$. Both series converge absolutely, even after multiplication by any fixed power of $\log n$. Write $L=-\zeta'/\zeta$. At $s_{jk}=2k+3+2a_j$ the entries of $V_1$ are $\zeta^{(m)}(s_{jk})$ and those of $V_\Lambda$ are $L^{(m)}(s_{jk})$, by locally uniform differentiation of the two Dirichlet series.

The finite detector is also developed in §§58 and 60 of the [register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt). We use a sign-change argument valid for nonconsecutive rows to make the two-way matrix conversion explicit.

**Finite separation theorem.** Both square matrices are invertible. For any column $g$ on $I$, write $\tilde g$ for its zero extension to $J$. Then

$$
D=V_1\tilde g,\qquad M=V_\Lambda\tilde g,\qquad
\boxed{D=V_1 V_\Lambda^{-1}M,\qquad M=V_\Lambda V_1^{-1}D.}
$$

For the gradient of $P$ at $Z$, these are the ordinary responses $D_P(a_j)$ and the principal signed moment responses $M_P(2a_j)$. Either zero vector forces $g=0$. This is an exact change of coordinates on a finite block. A single ordinary entry generally differs from its weighted counterpart.

### Proof of finite separation

First use the following real zero bound. A nonzero sum of real exponential polynomials $\sum_{\ell=1}^h e^{\lambda_\ell t}p_\ell(t)$ with distinct real exponents and nonzero polynomials has at most $\sum_\ell(\deg p_\ell+1)-1$ real zeros counted with multiplicity. For one term this is the polynomial bound. For the induction, divide by the first exponential and differentiate $\deg p_1+1$ times. The first term disappears. On each other polynomial the differentiated operator is $(\partial_t+\lambda_\ell-\lambda_1)^{\deg p_1+1}$, preserving its degree and nonzero leading coefficient up to a nonzero factor. The induction hypothesis applies, so the differentiated function is nonzero. Rolle's theorem with multiplicities on any finite collection of zeros gives the claimed bound for the original sum. This also proves linear independence.

Suppose $V_b c=0$ with $c\ne0$. All entries are real, so take a nonzero real or imaginary part of $c$. Set

$$
f(t)=\sum_{(k,m)\in J}c_{km}(-t)^m e^{-(2k+3)t}.
$$

The zero bound makes $f$ nonzero with at most $d-1$ zeros. Along the increasing sequence $\log n$ with $b(n)>0$, discard zeros of $f$. Infinitely many points remain, since the support includes every prime. There are at most $d-1$ sign changes. Put one point strictly between successive retained arguments at each sign change. Write $h$ for the number of such points.

There is a nonzero real linear combination $B(t)$ of the first $h+1$ functions $e^{-2a_jt}$ vanishing at these $h$ points, by homogeneous linear algebra. The same zero bound says that all these zeros are simple and there are no others. For $h=0$ just use one exponential. Choose its overall sign so $B(\log n)f(\log n)>0$ on every retained point. Taking this linear combination of the zero rows would give

$$
0=\sum_{n\ge1} b(n) B(\log n) f(\log n)>0.
$$

Absolute convergence justifies the combination. This contradiction proves the theorem. For $I=\varnothing$ gradient recovery is vacuous.

If $I$ contains every smaller derivative order at each $k$, then $d=|I|$ and the first $|I|$ shifts work. In the presence of gaps we claim the explicit padded bound only. For example $I=\{(0,0),(0,2),(1,0)\}$ uses $d=4$. There is no claim that its first three shifts are invertible. For the smaller matrix with columns in $I$, injectivity follows by zero extension.

## 2. A circle measure from the principal witness

Use the principal completion

$$
\xi(s)=\tfrac12s(s-1)\Gamma_{\mathbb R}(s)\zeta(s),\qquad
\Gamma_{\mathbb R}(s)=\pi^{-s/2}\Gamma(s/2).
$$

Assume a principal AHVR CharacterWitness with real ordinates $\gamma_i$ indexed by occurrences. Its reference summability gives $\sum_i x_i<\infty$ for $x_i=(1+\gamma_i^2)^{-1}$. The theorem poissonIdentity_of_characterWitness at height zero gives, for real $s>1$ and $u=s-1/2$,

$$
q(s)=\frac{\xi'(s)}{\xi(s)}
=\sum_i\frac{u}{u^2+\gamma_i^2}.
$$

Indeed the source gives the real part. Schwarz reflection makes both $\xi(s)$ and $\xi'(s)$ real there, and $\xi(s)>0$ by the product formula. No multiplicity factor is added to the occurrence index.

Put $w=w(s)=(u-1)/(u+1)$, $c_i=1-2x_i$ and $z_i^\pm=c_i\pm \mathrm{i}\sqrt{1-c_i^2}$. Define the finite positive measure

$$
\nu=\frac12\sum_i x_i(\delta_{z_i^+}+\delta_{z_i^-}),\qquad
r_n=\int_{\mathbb T} z^n\,d\nu(z),\qquad r_0=\sum_i x_i .
$$

At $\gamma_i=0$ the two atoms coincide and their two half masses add to one occurrence. Splitting each weight gives the real part of a circle phase without imposing symmetry on the witness index. For $H(w,z)=(1+wz)/(1-wz)$, direct algebra gives

$$
\frac{x_i}{2}\bigl(H(w,z_i^+)+H(w,z_i^-)\bigr)
=x_i\frac{1-w^2}{1-2c_iw+w^2}
=\frac{u}{u^2+\gamma_i^2}.
$$

On $|w|\le R<1$ the integrand is bounded by $(1+R)/(1-R)$. Its power series converges uniformly there. Thus

$$
F(w)=\int H(w,z)\,d\nu(z)=r_0+2\sum_{n\ge1}r_n w^n,\qquad |r_n|\le r_0.
$$

The real-axis calculation gives $\xi'=\xi F(w(s))$ for real $s>1$. Both sides are holomorphic on $\Re s>1/2$, so the identity theorem extends the product identity there under the witness hypothesis. In particular $q=F\circ w$ on $\Re s>1$. This argument uses no prior full-disk continuation of the progression germ.

### 2.1. The probability measure required by the squared completion

This derives hypothesis (H) of [the B-Tier register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt), §62.7, **under the principal witness**. In the following, $t$ runs over distinct values of $\gamma_i^2$ and $m_t$ is the number of occurrences with that square. Reference summability implies local finiteness of the multiset. The series

$$
Q(u)=\sum_t m_t\frac{u}{u^2+t}
$$

is meromorphic on the entire plane. On $|u|\le R$ with $R\ge1$ the tail $t>2R^2$ is bounded termwise by $2R m_t/t$, a summable majorant. The finite remaining part contains all possible poles in the disk. Since $Q(u)=\xi'(1/2+u)/\xi(1/2+u)$ for real $u>1/2$, the two functions agree meromorphically.

There is no central occurrence. Indeed the alternating eta series at $1/2$ is positive by pairing terms, and $\eta(1/2)=(1-\sqrt{2})\zeta(1/2)$ gives $\xi(1/2)\ne 0$. The residue of $Q$ at zero would be $m_0$. For $t>0$ its residue at $i\sqrt t$ is $m_t/2$. The logarithmic derivative of an entire function has positive integer residue at each pole. Thus $n_t=m_t/2$ is a positive integer for every represented $t$. This argument establishes the factor two without assuming a pairing of labels.

Define

$$
\kappa=\sum_{t>0}\frac{n_t}{t}
       =\frac{\xi''(1/2)}{2\xi(1/2)},\qquad
\boxed{\displaystyle \sigma=\sum_{t>0}\frac{n_t}{\kappa t}
                  \,\delta_{1/(\kappa t)} .}
$$

The sum is finite by the tail estimate and positive since $\xi$ is nonconstant, for instance by growth on the positive real axis. The derivative formula follows from $Q(0)=0$ and $Q'(0)=2\kappa$. Each $\kappa t\ge n_t\ge1$, so $\sigma$ is supported on $[0,1]$ and has total mass one. Direct substitution yields exactly

$$
\boxed{\displaystyle
\frac{\xi'(s)}{\xi(s)}
=\int_{[0,1]}\frac{2\kappa u}{1+\kappa y u^2}\,d\sigma(y),
\qquad u=s-\tfrac12,\quad\Re s>1 .}
$$

Equivalently, the product $\prod_{t>0}(1+u^2/t)^{n_t}$ converges locally uniformly by finiteness of $\kappa$. Its logarithmic derivative is $Q$ off its zeros. Comparing at zero and continuing gives $\xi(1/2+u)/\xi(1/2)$ equal to this product. The ratio determines $\kappa$ and fixes $\sigma$ uniquely, since expansion of the integral near $u=0$ determines every moment and polynomials are dense on $[0,1]$.

The meromorphic identity places every ξ zero on the critical line **conditional on the witness**. This explains why assuming an exact principal witness carries substantial content. A weak prime-counting limit has not been used to construct it.

## 3. An explicit triangular transform, with a bounded inverse

Define the principal interval moments $A_j=\sum_i x_i^{j+1}$. The Chebyshev polynomials $T_n(\cos\theta)=\cos(n\theta)$ give

$$
r_n=\sum_{j=0}^n [X^j]T_n(1-2X)\,A_j.
$$

The diagonal is $1$ for $n=0$ and $(-1)^n 2^{2n-1}$ for $n\ge1$, by the leading coefficient of $T_n$. The exact inverse is

$$
A_j=4^{-j}\left[\binom{2j}{j}r_0+
 2\sum_{n=1}^j(-1)^n\binom{2j}{j-n}r_n\right].
$$

Indeed $x=\sin^2(\theta/2)$ when $\cos\theta=1-2x$. Expand $(2-e^{i\theta}-e^{-i\theta})^j/4^j$ by the binomial theorem and group conjugate powers. Integrating gives the formula. Its absolute row sums are exactly one by binomial symmetry. All finite inverse sections agree on common rows and have $\ell^\infty$ operator norm one. The inverse transpose has $\ell^1$ operator norm one, so absolutely summable dual weights transport with no increase of that norm.

The first rows are $r_1=A_0-2A_1$ and $r_2=A_0-8A_1+8A_2$. These are moments of the principal witness just constructed. Identifying them with any separately named KGRH progression coefficients would require an additional theorem. In particular, no specialization of a modulus $L\ge2$ structure to modulus one is used.

### 3.1. Exact conversion to the symmetric arithmetic RR coefficients

The circle moments $r_n$ in this note are **different coordinates** from the symmetric coefficients $R_n(b)$ in register §62. Write $c=3/2$, $s(w)=c+2w/(1-w)$, and $C$ for the correction in §4. In a neighborhood of zero let

$$
E(w)=L(c)-L(s(w))=\sum_{\ell\ge0}e_\ell w^{\ell+1},\qquad
c_j=[w^j]C(s(w)).
$$

Since $L=C-q$ and $q(s(w))=F(w)$ one has $e_\ell=2r_{\ell+1}-c_{\ell+1}$. For the symmetric transform put

$$
S(z^2)=\frac{L(c-z)-L(c+z)}{4z},\quad
\psi_b(v)=\frac{16b^2}{\pi^2}\arctan^2\sqrt v,\quad
R_n(b)=[v^n]S(\psi_b(v)).
$$

Extracting odd powers from $E(z/(2+z))$ and composing gives the finite formula

$$
R_n(b)=\sum_{j=0}^n [v^n]\psi_b(v)^j\,2^{-2j-2}
\sum_{\ell=0}^{2j}(-1)^\ell\binom{2j}{\ell}
             (2r_{\ell+1}-c_{\ell+1}).
$$

Indeed $[z^{2j+1}](z/(2+z))^{\ell+1}=2^{-2j-1}(-1)^\ell\binom{2j}{\ell}$ for $\ell\le2j$, and the antisymmetric difference contributes the remaining factor $1/2$. Thus row $n$ uses through circle moment $r_{2n+1}$ with final multiplier $2^{-2n-1}(16b^2/\pi^2)^n$. At order zero $R_0=(2r_1-c_1)/4$. The measure mass $r_0$ is absent. This is a germ calculation, with no claim that the wide principal RR power series converges throughout the disk. The pole of $L$ at 1 remains. The probability measure in §2.1 can also be used directly in the positive kernel of register §62.7.

## 4. The exact weighted pairing and a finite tail bound

Let $g_{km}=(\partial_{km}P)(Z)$, $s_i=2k_i+3+2a$ for a fixed positive shift $a$, and $w_i=w(s_i)$. Put

$$
C(s)=\frac1s+\frac1{s-1}-\frac12\log\pi+\frac12\psi(s/2),
\qquad \psi=\Gamma'/\Gamma .
$$

Since $L=C-q$, the weighted response is

$$
\begin{aligned}
M_P(2a)&=b_{P,a}+\sum_{n\ge1}\eta_{P,a,n}r_n,\\
b_{P,a}&=\sum_{i\in I}g_i C^{(m_i)}(s_i)
                -r_0\sum_{i:\,m_i=0}g_i,\\
\eta_{P,a,n}&=-2\sum_{i\in I}g_i
     \left.\frac{d^{m_i}}{ds^{m_i}}w(s)^n\right|_{s=s_i}.
\end{aligned}
$$

The constant term matters at derivative order zero. The minus sign comes from subtracting the completed logarithmic derivative. The derivatives here are with respect to the original complex argument.

Choose $\max_i|w_i|<R<\rho<1$. Choose radii $\delta_i>0$ with $|w(s)|\le R$ on each closed disk of radius $\delta_i$ about $s_i$ in $\Re s>1$. Cauchy's estimate gives

$$
|\eta_{P,a,n}|\le B R^n,\qquad
B=2\sum_i |g_i|m_i!\,\delta_i^{-m_i}.
$$

Thus the unscaled pairing truncated after degree $N$ has error at most $r_0B R^{N+1}/(1-R)$. For a finite block take the maximum over its finitely many nodes in choosing $R$. No uniform radius for unbounded shifts is needed.

For $0<\rho<1$ convolve $\nu$ on the circle with the probability measure having density $(1-\rho^2)/|1-\rho e^{it}|^2$ relative to $dt/(2\pi)$. Call the result $\nu_\rho$. Expanding both geometric factors of the density shows its $n$th moment is $\rho^{|n|}$. Hence $\int z^n d\nu_\rho=\rho^nr_n$ for $n\ge0$. This gives the scaled positive measures by construction. At the selected scale,

$$
\boxed{M_P(2a)=b_{P,a}+
 \int_{\mathbb T}\left(\sum_{n\ge1}
       \eta_{P,a,n}\rho^{-n}z^n\right)d\nu_\rho(z).}
$$

The integrand tail is uniformly bounded by $B(R/\rho)^{N+1}/(1-R/\rho)$. For an entire finite block, multiply its vector of constants and integrands by the fixed matrix $V_1 V_\Lambda^{-1}$ from §1 to obtain an ordinary block formula as well. This exact operation uses both arithmetic matrices. It gives no independent proof of cancellation.

## 5. Direct ordinary reconstruction and normalization

A second evaluation of ordinary jets avoids the finite matrix conversion. On $\Re s>1$ define

$$
X_0(s)=\frac{\pi}{6}\exp\left(\int_2^s F(w(v))\,dv\right),\qquad
X_{n+1}(s)=\sum_{j=0}^n\binom nj X_j(s)(F\circ w)^{(n-j)}(s).
$$

The integral is path independent on this half-plane. The initial value follows from $\xi(2)=\zeta(2)/\pi=\pi/6$. The quotient of $\xi$ by the displayed nonzero exponential solution has zero derivative and equals one at 2. Thus $X_0=\xi$. Differentiating $\xi'=\xi(F\circ w)$ $n$ times proves by induction that $X_n=\xi^{(n)}$. With $G(s)=2\Gamma_{\mathbb R}(s)^{-1}/[s(s-1)]$ the ordinary entries are

$$
\zeta^{(m)}(s)=\sum_{j=0}^m\binom mj G^{(m-j)}(s)X_j(s).
$$

The PreLean table seeds order zero with the actual $\xi(s)$, and uses the real trace on $s>1$. It transfers derivatives along the real axis by equality on an open interval and the derivative of an analytic restriction. This avoids any unproved exchange of an infinite sum and a derivative. The integral reconstruction and circle formula are paper results.

## 6. What strict positivity detects

For one fixed $a$, the pairs $(s_i,m_i)$ are distinct and $0<w_i<1$. The functions

$$
K_i(z)=\left.\partial_s^{m_i} H(w(s),z)\right|_{s=s_i}
$$

have a strictly positive definite Gram matrix in $L^2(\nu)$. To see why, first observe that $\nu$ has infinite support. Otherwise only finitely many $x_i$ could occur, each with finite multiplicity by summability. The witness would give $q(s)=O(1/s)$ on the positive real axis. The completion instead gives $q(s)=\tfrac12\log(s/(2\pi))+O(1/s)$ as $s\to+\infty$ by the digamma asymptotic and the absolutely convergent logarithmic derivative series.

A zero norm would force a rational combination of the $K_i$ to vanish on the infinite support, hence identically after clearing denominators. At each pole $z=1/w_i$ take the highest order $m_i$ for that node. Writing $H=2/(1-wz)-1$ gives leading numerator $2m_i!(w'(s_i)z)^{m_i}$ over $(1-w_i z)^{m_i+1}$. It is nonzero at the pole. Descending in order at each node forces every coefficient to vanish. When combining shifts, group repeated pairs first.

This is a statement about the Gram matrix of these kernels. No equality with the GP Gram matrix has been proved. A zero mean need not give a zero norm. For example $z-r_1/r_0$ has zero mean and positive norm for this measure.

## 7. Exact outstanding implication and source index

For a fixed finite block, the following implication would suffice for every polynomial relation. The shifts are specified by the support.

$$
P(Z)=0 \quad\Longrightarrow\quad
 b_{P,a}+\int_{\mathbb T}\sum_{n\ge1}\eta_{P,a,n}\rho^{-n}z^n\,d\nu_\rho(z)=0
 \quad(1\le a\le d).
$$

Here $\rho$ is chosen as in §4 and $d$ as in §1. Section 4 identifies the conclusion with vanishing of the **weighted** response. If this implication holds for all relations, §1 forces every relation gradient to vanish. A nonzero relation of minimal total degree would then have a nonzero partial derivative of smaller degree that is also a relation, impossible in characteristic zero. Conversely, if the relation ideal is zero, the implication is immediate. This explains its strength. Neither the witness nor the matrix identities establish it.

### Relation to the adaptive receiver and the Euler perturbation

The [register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt), §65, gives a more flexible target. Across **all** nonzero rational relations it suffices to obtain one positive integer shift per relation and one zero response in either channel. Section 4 here represents its weighted choice and §5 its ordinary choice. A single scalar equation for one gradient of dimension greater than one does not invert either matrix.

Section 66 replaces $\zeta(s)$ by $\zeta(s)e^{-\epsilon A(p^{-s})}$ and preserves its zero divisor. After the same completion the logarithmic derivative changes by $\epsilon\log(p)\,p^{-s} A'(p^{-s})$, a nonzero entire function for the indicated nonconstant $A$ and $\epsilon\ne0$. If both completions admitted the exact reference-summable trace of §2, the residue calculation in §2.1 would force identical squared multiplicities and therefore identical traces. This contradicts the displayed change. Thus the exact trace excludes that perturbation even though a finite RR prefix can agree. This isolates an input sensitive to the example. Excluding that family does not give the needed zero pairing.

### Source dependencies

- [CharacterWitness](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/project/src/AHVRBuild.lean) supplies the reference sum and amplitude law.
- [Principal completion](../LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/project/src/AHVRCharacter.lean) fixes the normalization. [Poisson identity](../LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeIdentification.lean) recovers the real part from the witness.
- [Prime moments](../LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeMoments.lean) supplies the Euler-germ derivative identity.
- [AHVRPrincipalXiJets.lean](../Irrationality-operator/FDSN_OZDI_TRANSFER/PreLean/DAI/AHVRPrincipalXiJets.lean) gives the concrete provider and finite Bell table. [AHVRPrincipalWitnessJets.lean](../Irrationality-operator/FDSN_OZDI_TRANSFER/PreLean/DAI/AHVRPrincipalWitnessJets.lean) attaches the actual witness, the signed moments and the ordinary detector. These are source candidates only. Their dependency resolution and native results remain unverified.
- [RR interface audit](AHVRPNT_RR_P_ADMISSION_INTERFACE_AUDIT.md) records the distinct progression package. Its matrix and measure are still free fields for purposes of this argument.

---

[DAI overview](README.md) · [Unified register](PNT_DAI_OZDI_CONDITIONAL_CLOSURE_B-TIER.txt#L6375) · [P-admission and GP/HVR](PNT_DAI_P_ADMISSION_GP_HVR_MERGED_SPINE.md)
