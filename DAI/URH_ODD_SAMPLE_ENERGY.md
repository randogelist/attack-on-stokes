# Locating the rightmost zeros from reciprocal odd samples

**Paper argument.** See the [Lean results and hypotheses](URH_ODD_SAMPLE_BRIDGE.md) for the part checked on Worker 1.

Fix a primitive Dirichlet character $\chi$, including the conductor-one case $L(s,\chi)=\zeta(s)$. A finite binomial transform of the samples $1/L(3,\chi),1/L(5,\chi),\dots$ detects the rightmost real part of the nontrivial zeros through the growth of a positive sum. The growth exponent is a limit along **all** cutoffs. The result also holds after deleting any finite initial segment or retaining a fixed arithmetic progression of odd arguments.

For ordinary zeta this gives a criterion using only the actual order-zero values. For each other character the criterion uses that character's own samples. The estimate needed to conclude RH is still open within this argument. Section 8 extends the sufficient subsequence test to further analytic families by a smooth cutoff.

## 1. Statement

Let $\beta=\max(1/2,\sup_\rho\Re\rho)$ over zeros in $0<\Re\rho<1$ of this $L$-function, and let $\delta=\beta-1/2$. Use $\beta=1/2$ if there are no such zeros. Choose any fixed odd integer $a\ge3$ and fixed even integer $d\ge2$. Define

$$
 c_k=\sum_{j=0}^k(-1)^j\binom{k}{j}\frac1{L(a+dj,\chi)},\qquad
 p=\frac{2a-1}{d},\qquad
 V(N)=\sum_{0\le k<N}(k+1)^{p-1}|c_k|^2 .
$$

**Theorem.** For integers $N\to\infty$,

$$
 \boxed{\displaystyle
 \lim_{N\to\infty}\frac{\log(1+V(N))}{\log N}=\frac{2\delta}{d}.}
 \tag{1}
$$

More precisely, if $\rho$ has real part $b\ge1/2$ and multiplicity $h\ge1$, then for every sufficiently large $N$,

$$
 V(N)\gg_{\chi,\rho,a,d}
 \begin{cases}
 N^{(2b-1)/d}(\log N)^{2h-2},&b>1/2,\\
 (\log N)^{2h-1},&b=1/2.
 \end{cases}
 \tag{2}
$$

Thus for $a=3,d=2$ the weight is $(k+1)^{3/2}$ and the exponent is exactly $\delta$. Combining conjugation and the functional equation reflects $\rho$ to $1-\overline\rho$ for this same character. Since $c_0\ne0$ by the Euler product, the critical-line assertion for the fixed character is equivalent to the existence of a sequence of cutoffs tending to infinity with $V(N)=N^{o(1)}$. An $O(\log N)$ bound would also force simplicity by (2).

The proof uses the Euler product on $\Re s>1$, the standard continuation and zero symmetries of a primitive Dirichlet $L$-function, and the fixed-character estimate

$$
 M(t)=\sum_{n\le t}\mu(n)\chi(n)\ll_{\chi,\eta}t^{\beta+\eta}
 \quad(\eta>0).
 \tag{3}
$$

The project's [Li_64 argument](https://github.com/randogelist/attack-on-stokes/blob/6fd7dc0823ce79b881eb0aabec271ab656ec1a10/Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/URH_MOBIUS_HARDY_GRAM.md#L111-L175) supplies (3) at the actual abscissa. We use (3) only for the upper estimate and continuation. The lower bounds need no cancellation estimate for $M$.

## 2. Binomial moments and the upper bound

Write $u_n=\mu(n)\chi(n)$. Absolute convergence and the finite binomial theorem give

$$
 c_k=\sum_{n\ge1}u_n n^{-a}(1-n^{-d})^k .
 \tag{4}
$$

The zeroth power at $n=1,k=0$ is one. In particular $|c_k|\le\zeta(a)$. For $k\ge1$ set $w_k(t)=t^{-a}(1-t^{-d})^k$. Then

$$
 w_k'(t)=t^{-a-1}(1-t^{-d})^{k-1}[(a+dk)t^{-d}-a].
$$

For $t\ge1$, $|w_k'(t)|\le C_{a,d}t^{-a-1}e^{-k/(2t^d)}$. Indeed, with $v=t^{-d}$ we have $(1-v)^{k-1}\le e\,e^{-kv}$ and $(1+kv)e^{-kv/2}$ is bounded. The derivative estimate holds for $k=0$ directly. Partial summation from $1^-$ accounts for $u_1$ and gives

$$
 |c_k|\ll\int_1^\infty |M(t)|t^{-a-1} e^{-k/(2t^d)}\,dt
 \ll_\eta (k+1)^{(\beta+\eta-a)/d}
 \tag{5}
$$

for $0<\eta<a-\beta$, by substituting $v=k/(2t^d)$ when $k\ge1$. Consequently the summand of $V(N)$ is $O_\eta((k+1)^{-1+(2\beta-1+2\eta)/d})$, proving the upper half of (1).

There is also a direct comparison with the [Li_75–Li_78 prefix energy](https://github.com/randogelist/attack-on-stokes/blob/6fd7dc0823ce79b881eb0aabec271ab656ec1a10/Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/URH_DIRECT_MERTENS_ENERGY.md#L117-L181). For any $Y\ge1$,

$$
 V(N)\ll_{a,d}\int_1^Y |M(t)|^2\,\frac{dt}{t^2}+N^pY^{2-2a}.
 \tag{6}
$$

To see this, split the first integral in (5) at $Y$. The tail is $O(Y^{1-a})$ by $|M(t)|\le t$. On the initial interval use Cauchy–Schwarz with measure $t^{-a-1}e^{-k/(2t^d)}dt$, whose mass is $O((k+1)^{-a/d})$ by the same substitution. After squaring and summing, the coefficient inside the integral is bounded by

$$
 t^{-a-1}\sum_{k\ge0}(k+1)^{(a-1)/d-1}e^{-k/(2t^d)}
 \ll t^{-2}.
$$

The last bound follows by summing first up to $t^d$, then over successive dyadic blocks using the exponential decay. This proves (6). In particular a subpower direct energy along $Y\to\infty$ gives the same conclusion for $V$ along $N=\lfloor Y^{(2a-2)/p}\rfloor$.

## 3. Analytic continuation from the samples

For $\Re s>\beta$ one has the normally convergent Newton expansion

$$
 \frac1{L(s,\chi)}=\sum_{k\ge0}(-1)^k
 \binom{(s-a)/d}{k}c_k,
 \tag{7}
$$

with a removable value at the principal pole. For $z$ in any compact subset of $\mathbb C$, the bound $|\binom zk|\ll(k+1)^{-\Re z-1}$ follows for large $k$ from
$(-1)^k\binom zk=\Gamma(k-z)/(\Gamma(-z)\Gamma(k+1))$ and the uniform gamma ratio estimate. The reciprocal gamma factor vanishes at nonnegative integers. Equation (5) therefore gives local normal convergence on the stated half-plane.

To identify the sum, start with $\Re s>1$. In (4) replace $u_n$ by $|u_n|$ and bound the series by the same argument as (5) with $t$ in place of $|M(t)|$. The absolute double series is bounded by a constant times $\sum_k(k+1)^{-1+(1-\Re s)/d}$. Interchange sums and use the binomial series at $1-n^{-d}$ to get $n^{a-s}$ in the inner sum. The resulting Dirichlet series equals $1/L(s,\chi)$. Analytic continuation gives (7).

If $V(N)=N^{o(1)}$ at all large $N$, dyadic Cauchy–Schwarz also proves normal convergence of (7) for $\Re s>1/2$. The block $K\le k<2K$ contributes at most $O(V(2K)^{1/2}K^{(1/2-\Re s)/d})$ uniformly on compact sets. A subsequence bound alone does not justify this step. The next argument explains why a subsequence suffices nonetheless.

## 4. A lower bound at every cutoff

Take the expectation at a Poisson random index of mean $x$. Define

$$
 R(x)=e^{-x}\sum_{k\ge0}c_k\frac{x^k}{k!}
     =\sum_{n\ge1}u_n n^{-a}e^{-x/n^d},\quad x\ge0 .
$$

Absolute summability in (4) justifies the equality. The identity $\mu*1=\mathbf{1}_{\{1\}}$ and complete multiplicativity of $\chi$ give the exact convolution

$$
 \sum_{\ell\ge1}\chi(\ell)\ell^{-a}R(x/\ell^d)=e^{-x}.
 \tag{8}
$$

Both factors are absolutely summable in the expanded double series. Fix a zero $\rho$ as in (2), put $r=h-1$, and take $z$ in a closed disk about $\rho$ lying in $0<\Re z<1$. Write

$$
 s(z)=(a-z)/d,\quad
 G_X(z)=\int_0^X e^{-x}x^{s(z)-1}dx,\quad
 A_z(T)=\sum_{\ell\le T}\chi(\ell)\ell^{-z}.
$$

For $T<1$ set $A_z(T)=0$. Integrate (8) on $[0,X]$ against $x^{s(z)-1}dx$ and substitute $y=x/\ell^d$. This gives

$$
 G_X(z)=\int_0^X y^{s(z)-1}R(y)A_z((X/y)^{1/d})\,dy.
 \tag{9}
$$

The interchange is absolutely convergent since $R$ is bounded and $\Re s(z)>0$.

Let $\iota$ be one for conductor one and zero otherwise. For $T\ge1$,

$$
 A_z(T)=L(z,\chi)+\iota\frac{T^{1-z}}{1-z}+T^{-z}B_z(T),
 \qquad |B_z(T)|\ll 1.
 \tag{10}
$$

Indeed $H(t)=\sum_{\ell\le t}\chi(\ell)-\iota t$ is bounded by periodicity or by the floor function. Partial summation gives
$B_z(T)=H(T)-zT^z\int_T^\infty H(t)t^{-z-1}dt$, first to the right of one and then by continuation. The bound is uniform on the disk, so Cauchy's estimates bound every fixed derivative of $B_z(T)$ at $\rho$ uniformly in $T$.

Set $T=(X/y)^{1/d}$. The following difference of (9) removes the principal main term.

$$
 \begin{aligned}
 J_X(z)&=X^{z/d}\big[G_{2X}(z)-2^{(1-z)/d}G_X(z)\big]\\
 &=\int_0^{2X} y^{a/d-1}R(y)K_z(T)\,dy,\\
 K_z(T)&=T^z\big[A_z(2^{1/d}T)-2^{(1-z)/d}A_z(T)\big].
 \end{aligned}
 \tag{11}
$$

For $T\ge1$, the main terms of (10) cancel. The only term with a potential growth factor $T^z$ is $(1-2^{(1-z)/d})T^z L(z,\chi)$, whose derivatives through order $r$ vanish at $\rho$. The other terms are bounded with their derivatives by (10). For $2^{-1/d}\le T<1$ the sums have at most one term. Thus $|\partial_z^r K_z(T)|_{z=\rho}\ll1$ uniformly. Differentiation in (11) for fixed $X$ is justified on a smaller disk by (10) and the integrable majorant $C_X y^{(a-\max\Re z)/d-1}(1+|\log y|^r)$ near zero.

On the other side, $G_X(z)$ and its first $r$ derivatives approach the corresponding derivatives of $\Gamma(s(z))$ exponentially fast, by the omitted integral from $X$ to infinity. Hence

$$
 \frac{J_X^{(r)}(\rho)}{X^{\rho/d}(\log X/d)^r}
 \longrightarrow (1-2^{(1-\rho)/d})\Gamma((a-\rho)/d)\ne0.
$$

The first factor is nonzero because $b<1$. Comparing with (11) gives, for every sufficiently large $X$,

$$
 X^{b/d}(\log X)^r\ll
 \int_0^{2X} y^{a/d-1}|R(y)|\,dy.
 \tag{12}
$$

Write $W(Z)=\int_0^Z y^{p-1}|R(y)|^2dy$. The square of the integral on the right of (12) is bounded by $W(2X)\int_0^{2X} y^{1/d-1}dy$. Therefore

$$
 W(2X)\gg X^{(2b-1)/d}(\log X)^{2r}.
 \tag{13}
$$

At $b=1/2$ one more logarithm follows by averaging (12). Put $F(y)=y^{p/2}|R(y)|$. Divide (12) by $X^{1/(2d)}$ and use Cauchy–Schwarz with measure $(y/X)^{1/(2d)}dy/y$ on $(0,2X]$, of constant total mass. This yields

$$
 (\log X)^{2r}\ll\int_0^{2X}(y/X)^{1/(2d)}F(y)^2\,dy/y.
$$

Integrate in $dX/X$ from a fixed sufficiently large $X_0$ to $Z$. For each fixed $y$ the inner integral of $(y/X)^{1/(2d)}dX/X$ over $X\ge y/2$ is bounded independently of $y$. Nonnegative interchange gives $W(2Z)\gg(\log Z)^{2r+1}$.

## 5. Returning to finite prefixes

Jensen's inequality for Poisson weights gives

$$
 W(N/2)\le\sum_{k\ge0}\frac{|c_k|^2}{k!}
 \int_0^{N/2} x^{k+p-1} e^{-x}\,dx .
$$

For $k<N$ the integral divided by $k!$ is at most $\Gamma(k+p)/\Gamma(k+1)\ll_p(k+1)^{p-1}$, valid also when $p<1$. For $k\ge N$ use $|c_k|\le\zeta(a)$ and
$\sum_{k\ge N}e^{-x}x^k/k!\le2^{-N}e^x$, by inserting $2^{k-N}\ge1$. Therefore

$$
 W(N/2)\ll_{a,d} V(N)+N^p e^{-(\log 2-1/2)N}.
$$

Taking $X=N/4$ in (13) and using the strengthened critical-line bound proves (2). For $\beta>1/2$ take the supremum of the resulting lower exponents over zeros with $b>1/2$. The constants may depend on the zero because each lower bound holds eventually at every cutoff. For $\beta=1/2$ use the nonnegative lower limit. Combining with (5) proves (1).

## 6. The same exponent from the project's rational iteration

For $a=3,d=2$, let $V_D$ use the rational numbers $D_k$ of the [even-row construction](URH_ODD_SAMPLE_BRIDGE.md) in place of $c_k$ for zeta. There are constants $A>0$ and $0<r<1$ with $|D_k-c_k|\le A r^k$ by the Lean theorem `diag_error`. The weighted Euclidean triangle inequality on each prefix gives

$$
 \left|\sqrt{V_D(N)}-\sqrt{V_\zeta(N)}\right|
 \le A\left(\sum_{k\ge0}(k+1)^{3/2}r^{2k}\right)^{1/2}<\infty .
$$

Thus $1+V_D$ and $1+V_\zeta$ are comparable uniformly in $N$. Their logarithms differ by $O(1)$. Equation (1) gives **the same rightmost-zero exponent from the rational iterates**, and a subpower subsequence for them suffices for ordinary RH. The normalized energy $W_{L_\chi}$ in the Lean guide has the same exponent as $V$ for each character by the two-sided term comparison. The function $W(Z)$ used for the Poisson integral in Sections 4–5 is a different quantity.

## 7. A character average and its limitation

Keep $a=3,d=2$. This section allows every character modulo $q\ge1$. With the common probabilities $p_k(m)$ from the [Lean guide](URH_ODD_SAMPLE_BRIDGE.md), define

$$
 S_{k,q}(r)=\sum_{m\equiv r\bmod q}p_k(m)\mu(m).
$$

The normalized moment is $\sum_{r\in(\mathbb Z/q)^\times}\chi(r) S_{k,q}(r)$. Character orthogonality on the finite unit group gives

$$
 \frac1{\varphi(q)}\sum_{\chi\bmod q}|c_k(L_\chi)/B_k|^2
 =\sum_{r\in(\mathbb Z/q)^\times}|S_{k,q}(r)|^2
 \le \max_r\sum_{m\equiv r\bmod q}p_k(m).
$$

Indeed the character average of $\chi(r)\overline{\chi(s)}$ equals one at $r=s$. Otherwise a character separating $r$ and $s$ exists by the finite abelian group decomposition, and translation by that character forces the average to vanish. For the inequality, the sum of absolute masses over the classes is at most one.

As a function of $m$, the mass $p_k(m)$ increases and then decreases, allowing an empty increasing part. For $k>0$ the derivative of the continuous weight on $m>1$ has the sign of $2k+3-3m^2$. For $k=0$ the weight is decreasing. On either side of an integer mode, omit the member of the chosen residue class closest to the mode on that side. Assign the mode to only one side. Each remaining member can be bounded by the average of the $q$ consecutive masses starting at it and moving toward the mode, including itself. The intervals are disjoint, and the two omitted masses cost at most $2\max_m p_k(m)$. Hence the last expression is at most $1/q+72/\sqrt{k+1}$, using `probability_max`. Summing with the relative weight gives

$$
 \frac1{\varphi(q)}\sum_{\chi\bmod q} W_{L_\chi}(N)
 \le \frac{2\sqrt N}{q}+72(1+\log N),\qquad N\ge1 .
$$

This is logarithmic on average for $q\ge\sqrt N$. For each **fixed** $q$, subpower growth of the residue-class square sum with the relative weight would suffice for every character at that modulus, since each nonnegative term is bounded by the total. The displayed estimate leaves a term of order $\sqrt N/q$ there. Enlarging the modulus changes the set over which one averages and does not settle a fixed twist.

## 8. Transfer to further sectors of the universal family

The lower-bound method also gives a **sufficient subsequence test for a larger class of objects** without using (3). For this section, suppose that a function $F$ and its reciprocal have absolutely convergent Dirichlet series on $\Re s>1$ with coefficients $v_m$ and $u_m$, respectively. Assume that $F$ continues meromorphically to $\Re s>1/2$, has at most a simple pole at $1$ and has polynomial growth in $|\Im s|$ on closed vertical strips in that half-plane as $|\Im s|\to\infty$. Form $c_k,V$ from $1/F$ as in Section 1. If $F(\rho)=0$ with $1/2<b=\Re\rho\le1$ and $\rho\ne1$, then

$$
 \liminf_{N\to\infty}\frac{\log(1+V(N))}{\log N}\ \ge\ \frac{2b-1}{d}.
$$

Here is a proof using a smooth cutoff to avoid any sharp summatory estimate for $v_m$. The coefficients satisfy $v*u=\mathbf{1}_{\{1\}}$ by uniqueness of absolutely convergent Dirichlet series. Thus (4) and the convolution (8) hold with these $u$ and $v$, and $|c_k|,|R(y)|\le\sum |u_m|m^{-a}$. Fix $1/2<\theta<b$. Choose a smooth function $\psi$ on $[0,\infty)$ equal to one near zero and supported in $[0,1]$. Take $\lambda>1$ with $c=\lambda^{(1-\rho)/d}\ne1$. Such a choice exists even at $b=1$ because $\rho\ne1$. Set

$$
 \phi(t)=\psi(t/\lambda)-c\psi(t),\qquad \Phi(t)=\phi(t^d).
$$

For $\Re w>0$ the Mellin transform of $\Phi$ is

$$
 \widehat\Phi(w)=(\lambda^{w/d}-c)\int_0^\infty \psi(t^d)t^{w-1}\,dt .
$$

Integration by parts continues the integral to the plane with only a simple pole at zero. The derivative of $t\mapsto\psi(t^d)$ has compact support away from zero, so repeated integration by parts gives rapid vertical decay on fixed strips. In particular $\widehat\Phi(1-\rho)=0$. By Mellin inversion on a line $\Re w>1-b$ and absolute convergence, for $T>0$,

$$
 \sum_{m\ge1}v_m m^{-\rho}\Phi(m/T)
  =\frac1{2\pi i}\int_{(\theta-b)} F(\rho+w)\widehat\Phi(w)T^w\,dw
  \ll_{\rho,\theta,F,\Phi} T^{\theta-b}.
$$

In shifting to the displayed line, $F(\rho)=0$ cancels the pole at $w=0$, and the prescribed vanishing of the transform removes the possible pole at $w=1-\rho$. The strip growth assumption and rapid decay justify the shift and the bound.

Integrate the convolution against $\phi(x/X)x^{(a-\rho)/d-1}\,dx$ and multiply by $X^{\rho/d}$. The absolute value on the exponential side is asymptotic to $X^{b/d}|(1-c)\Gamma((a-\rho)/d)|$ by dominated convergence. On the other side substitute $y=x/m^d$ as in (9). With $T=(X/y)^{1/d}$ the inner kernel is $T^\rho$ times the displayed sum, hence bounded by a constant times $T^\theta$. Its support has $y\le\lambda X$. Therefore

$$
 X^{(b-\theta)/d}\ll
 \int_0^{\lambda X} y^{(a-\theta)/d-1}|R(y)|\,dy
 \ll 1 + W(\lambda X)^{1/2}.
$$

The last step uses boundedness of $R$ below one and Cauchy–Schwarz above one, where the residual integral of $y^{(1-2\theta)/d-1}$ converges. Section 5 applies with the same bound on $|c_k|$ and $X=N/(2\lambda)$. This gives the lower exponent $2(b-\theta)/d$ at every sufficiently large cutoff. Let $\theta$ decrease to $1/2$.

Consequently, a subpower subsequence for each such $F$ rules out its right-hand zeros away from $1$. The subsequences can depend on the object. With the two-sided coverage in [the universal implication](URH_ODD_SAMPLE_BRIDGE.md), this forces the project's marked zeros onto the line. This paper extension additionally uses a direct series, a restriction on the pole at one and polynomial growth in vertical strips. One must still verify the hypotheses and coverage for the intended sectors.

## 9. What remains to prove

The [Li_22 single-digit identity](https://github.com/randogelist/attack-on-stokes/blob/6fd7dc0823ce79b881eb0aabec271ab656ec1a10/Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/UNIVERSAL_RH.md#L36-L70) supplies $L(2k+2j+3,\chi)$ for a fixed edited digit $j$ and all sufficiently large $k$ in its domain. Thus one can choose $a$ on this tail and use the whole progression $a,a+2,\ldots$. Arbitrary sparse sample indices would need a separate reconstruction step. The subsequence allowed in the corollary of (1) refers to the prefix cutoffs. Equation (1) gives a positive sum of finite expressions in those samples with the same zero-line criterion as [Li_78](https://github.com/randogelist/attack-on-stokes/blob/6fd7dc0823ce79b881eb0aabec271ab656ec1a10/Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/URH_DIRECT_MERTENS_ENERGY.md#L321-L340). The missing estimate is

$$
 \text{for every fixed primitive }\chi,\quad
 \liminf_{N\to\infty}\frac{\log(1+V(N))}{\log N}=0 .
$$

The [Li_31 starting estimate](https://github.com/randogelist/attack-on-stokes/blob/6fd7dc0823ce79b881eb0aabec271ab656ec1a10/Irrationality-operator/FRONTDOOR_SPECIALISATION_2/Links/URH_RIESZ_LAGUERRE.md#L239-L258) controls a different energy at $\sigma=1$. Neither that estimate nor a rational-rank theorem gives the required cancellation among reciprocal samples. Conversely no irrationality conclusion for a prescribed individual sample follows here.

The [Lean bridge](URH_ODD_SAMPLE_BRIDGE.md) checks (4) at $a=3,d=2$, the uniform majorant, the equal-index bound, the signed correlation reduction and the implications from an estimate at all dyadic cutoffs. The general progression, sharp exponent, multiplicity bounds, subsequence criterion, character average and smooth cutoff argument here are paper arguments. The [universal family definition](https://github.com/randogelist/attack-on-stokes/blob/6fd7dc0823ce79b881eb0aabec271ab656ec1a10/langlands-assembly/LanglandsAssembly/UniversalGrandRHBridge.lean#L20-L44) permits an abstract zero predicate. Applying this argument to all its objects would require an exact analytic realization and the corresponding estimates beyond the primitive Dirichlet sector.
