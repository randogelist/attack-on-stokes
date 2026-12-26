# What a single compact prime test detects

**Research draft · 26 December 2026**

Fix a primitive Dirichlet character $\chi$. In the sharp prime-power statistic with width $1/\sqrt{\log X}$, **every nonzero nonnegative continuous compact test** gives the same growth exponent, even on an arbitrarily short interval far from the origin. That exponent is the supremum of the horizontal displacements of the nontrivial zeros. The Fourier transform of the test may vanish.

Signed tests can cancel some zeros. We give an exact formula for which real parts they detect and show that a zero exponent already implies reconstruction for that individual test. No bound proving GRH is assumed or obtained.

## 1. Statistic and result

Let $q$ be the conductor, $\epsilon$ the parity, $\delta=\mathbf1_{q=1}$, $\Lambda$ the von Mangoldt function and $\psi=\Gamma'/\Gamma$. For integer $X\ge3$ put $Y=\log X$, $a=Y^{-1/2}$ and set

$$
 \begin{aligned}
 C(s)&=\delta/s+\tfrac12\log(q/\pi)+\tfrac12\psi((s+\epsilon)/2),\\
 A_X(t)&=\Re\left(C(s)-\sum_{n\le X}\frac{\chi(n)\Lambda(n)}{n^s}
             +\delta\int_1^X u^{-s}\,du\right),\qquad s=\tfrac12+a+it,\\
 P_X(f)&=\frac1\pi\int_{\mathbb R} f(t)A_X(t)\,dt .
 \end{aligned}
$$

Throughout, $f$ is real, continuous and compactly supported. An integral with no displayed domain runs over the real line. List distinct nontrivial zeros $\rho=\beta+i\gamma$ of $L(s,\chi)$ with multiplicities $m_\rho$. For each occurring real part define the continuous function

$$
 V_\beta(y)=\tfrac12\sum_{\Re\rho=\beta}m_\rho
       \big(f(\gamma-y)+f(\gamma+y)\big).
$$

The sum is locally finite. The symmetrization is forced by the real part in $A_X$. Let

$$
 b_f=\sup\big(\{0\}\cup\{\beta-1/2:\beta>1/2,\ V_\beta\not\equiv0\}\big),
 \qquad b_\chi=\sup_\rho|\Re\rho-1/2|.
$$

**Theorem.** For every such $f$,

$$
 \boxed{\limsup_{X\to\infty}\frac{\log(1+|P_X(f)|)}{\log X}=b_f.}
 \tag{1}
$$

The following three conditions are equivalent.

1. For every $\eta>0$, $P_X(f)=O_{\chi,f,\eta}(X^\eta)$.
2. The sequence $P_X(f)$ is bounded.
3. The reconstruction identity holds for this test,
   $$
   P_X(f)\longrightarrow\sum_{\Re\rho=1/2}m_\rho f(\gamma).
   \tag{2}
   $$

If the first nonzero moment $\int t^j f(t)\,dt$ has even order $j$, then $b_f=b_\chi$, and each condition is equivalent to GRH for $\chi$. This includes every test of nonzero integral and every nonzero even test. Any nonzero continuous compact test has a nonzero moment by polynomial approximation. For a real character and an odd test, $P_X(f)$ vanishes identically by symmetry. Thus a qualification on signed tests matters.

**Example.** For any real $\tau$ and $h>0$ the ordinary tent $f(t)=(1-|t-\tau|/h)_+$ works. At $\tau=0,h=1$ its Fourier transform is $2(1-\cos v)/v^2$, which vanishes at every nonzero multiple of $2\pi$. This example needs no specially chosen positive Fourier multiplier.

## 2. First remove the moving weight

Suppose $P_X(f)=O(X^\kappa)$ for $0\le\kappa<1/2$. Write $\widehat f(v)=\int f(t)e^{-itv}dt$. Introduce a real signed measure on $[0,\infty)$,

$$
 dA(v)=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
     \Re(\chi(n)\widehat f(\log n))\,\delta_{\log n}(dv)
        -\delta e^{v/2}\Re\widehat f(v)\,dv,
 \qquad A(u)=\int_{[0,u]}dA.
$$

Here $\delta_x$ is a unit atom. With $B(Y)=\int_{[0,Y]}e^{-v/\sqrt Y}\,dA(v)$ we have $B(\log X)=O(e^{\kappa\log X})$, since the integral of the completion term stays bounded. This estimate holds at every real $Y\ge1$. Indeed the gap from $\log\lfloor e^Y\rfloor$ to $Y$ is $O(e^{-Y})$ and contains no new atom. The continuous part there is $O(e^{-Y/2})$. The total variation up to $Y$ is $O_f((1+Y)e^{Y/2})$, and differentiating the tilt with respect to its upper parameter costs at most a bounded factor near $Y$ for large $Y$.

Integration by parts gives

$$
 B(Y)=e^{-\sqrt Y} A(Y)+Y^{-1/2}\int_0^Y e^{-v/\sqrt Y}A(v)\,dv.
$$

On $0\le v\le T$ let $M_T=\sup |A(v)|e^{-\kappa v-6\sqrt v}$. Solving for $A(Y)$, the integral after applying this normalization costs at most $M_T/2$ because

$$
 Y^{-1/2}\int_0^Y\exp\left((Y-v)/\sqrt Y-6(\sqrt Y-\sqrt v)\right)dv\le1/2.
$$

The term from $B$ and the initial bounded interval contribute a constant independent of $T$. Thus $A(Y)=O(\exp(\kappa Y+6\sqrt Y))$. Partial integration makes

$$
 F(s)=\int_{[0,\infty)} e^{-(s-1/2)v}dA(v)
$$

holomorphic for $\Re s>1/2+\kappa$. For $\Re s>1$, absolute convergence gives

$$
 F(s)=\tfrac12\int f(t)\big[D_\chi(s+it)+D_{\bar\chi}(s-it)\big]\,dt,
 \qquad D_\chi(s)=-L'(s,\chi)/L(s,\chi)-\delta/(s-1).
 \tag{3}
$$

The pole at one has been removed. We have kept the Fourier weight throughout.

## 3. Separating the real parts

We use the classical fixed-character zero-density theorem in its weak form. For fixed $\sigma>1/2$, the number of zeros with $\Re\rho\ge\sigma$ and $|\Im\rho|\le T$ is $o_\chi(T)$. In particular, if $\operatorname{supp}f\subset[-R,R]$, there are arbitrarily large $T$ for which neither $T$ nor $-T$ is within $R+1$ of any such ordinate. Indeed the excluded intervals in $[U,2U]$ have total length $o(U)$.

Suppose $\beta>1/2+\kappa$ occurs. Choose $1/2+\kappa<\sigma<\beta$, and take such a $T$. At heights up to $T+R+1$ there are only finitely many relevant zeros. Choose vertical sides strictly between $\sigma$ and $2$ enclosing this real part alone among those zeros. Take horizontal sides at heights $\pm T$. The direct integral in (3) is holomorphic near the boundary. It agrees there with $F$ by continuation from the line $\Re s=2$ along a horizontal gap and around the connected boundary. This does not assume continuation of the direct integral through its interior singularities.

For any polynomial $p$, integrate $p(s)F(s)$ around this rectangle. The result is zero. On the boundary (3) allows exchange of integration, since all shifted arguments stay away from poles on the compact set. The poles from a zero $\beta+i\gamma$ occur at $\beta+i(\gamma-t)$ and $\beta-i(\gamma-t)$ in the two summands. Taking residues and dividing by $-2\pi i$ gives

$$
 0=\int_{-T}^T p(\beta+iy)V_\beta(y)\,dy .
$$

Complex polynomials in $\beta+iy$ include all polynomials in $y$. Density gives $V_\beta=0$ on this interval. Letting the gap heights grow proves $b_f\le\kappa$, the lower bound in (1).

If the first nonzero moment is of even order $j$, take a gap height as above for any $\beta>1/2$ with $\sigma<\beta$. All shifted copies of each included zero fit completely inside $[-T,T]$. Expansion of $y^j$ gives

$$
 \int_{-T}^T y^j V_\beta(y)\,dy
 =\left(\int t^j f(t)\,dt\right)
    \sum_{\Re\rho=\beta,\ |\gamma|<T}m_\rho .
$$

This is nonzero for large enough $T$. The functional equation and conjugation reflect the zeros of this same character across $\Re s=1/2$. Hence $b_f=b_\chi$ in the asserted cases.

## 4. Upper bound with all cancellations retained

Define a measure for $x\ge1$ by

$$
 d\nu(x)=\sum_{n\ge2}\Lambda(n)\Re(\chi(n)\widehat f(\log n))\delta_n(dx)
       -\delta\Re\widehat f(\log x)\,dx .
$$

We show that its partial mass is $O_{\chi,f}(x^{1/2+b_f}\log^2(2x))$. The smoothing step below ensures that grouping by real part is absolutely justified.

Put $m_0=\operatorname{ord}_{s=0}L(s,\chi)$ and add $m_0\Re\widehat f(\log x)\,dx/x$ to $\nu$ to obtain $\nu_*$. This changes the partial mass by $O(\log(2x))$ and removes the possible trivial pole at zero. Mellin inversion for the once-integrated sum, followed by a shift to $\Re s=-1/2$, gives

$$
 \int_{[1,x]}(x-u)\,d\nu_*(u)
 =-\sum_\beta\int_{\mathbb{R}} V_\beta(y)
       \frac{x^{1+\beta+iy}}{(\beta+iy)(1+\beta+iy)}\,dy+O_{\chi,f}(x).
 \tag{4}
$$

To justify the formula, first fix $t$ in the support and use the kernel $x^{s+1}/(s(s+1))$ on $\Re s=2$ against $D_\chi(s+it)+m_0/(s+it)$. Then take the real part and integrate against $f(t)$. The kernel pole at zero costs $O_{\chi,f}(x)$ because the corrected function is regular on the whole compact part of the imaginary axis. The functional equation bounds the left integral by $O_{\chi,f}(\sqrt x)$. In the untwisted height variable choose upper and lower edges away from zero ordinates by $\gg_\chi 1/\log(2+|T|)$. The unit-height count and local partial fractions give a logarithmic derivative bound $O_\chi(\log^2(2+|T|))$ there. The edges may shift with $t$. All limiting residue sums converge absolutely uniformly for bounded $t$, since the kernel is quadratic in the denominator at large height and there are $O_\chi(\log(2+|T|))$ zeros per unit interval. The finitely many low zeros have strictly positive real parts. This proves (4), including the symmetrization.

Terms with $V_\beta=0$ disappear. For the others $\beta\le B=1/2+b_f$. Take the forward difference of (4) at step $h=\sqrt x$ and divide by $h$. The error is $O(\sqrt x)$. Replacing the result on the left by the partial mass costs $O_f((h+1)\log(2x))$ by the measure definition. On $|y|\le\sqrt x$ differentiate the kernel in $x$, obtaining a bound $O_{\chi,f}(x^B/(1+|y|))$ on the contributing set. On the complement bound the two endpoints separately by $O(x^{1+B}/(hy^2))$. The unit-height count, also valid after integration against $|f|$ on a compact support, gives the claimed $O_{\chi,f}(x^B\log^2(2x))$.

Partial summation of $\int_{[1,X]}x^{-1/2-a}\,d\nu(x)$ now gives $P_X(f)=O_{\chi,f}(1+X^{b_f}(1+\log X)^3)$. This proves the upper bound in (1).

## 5. Reconstruction at exponent zero

If $b_f=0$, the preceding partial mass estimate permits the integral of $x^{-s}d\nu(x)$ to infinity for $\Re s>1/2$. The omitted tail at $s=1/2+a$ is

$$
 O_{\chi,f}\left((1+\log X)^{5/2}e^{-\sqrt{\log X}}\right)
$$

by partial summation, integrating $e^{-av}(1+v)^2$ from $v=Y$ to infinity. We identify the infinite response before taking the limit.

Let $\Xi_\chi(s)=[s(s-1)]^\delta(q/\pi)^{(s+\epsilon)/2}\Gamma((s+\epsilon)/2)L(s,\chi)$. For real $s>1$, the completion term averaged against $f$ minus the integral of $x^{-s}d\nu$ is the integral against $f(t)$ of $\Re (\Xi_\chi'/\Xi_\chi)(s+it)$. The centered Hadamard product gives

$$
 \Re (\Xi_\chi'/\Xi_\chi)(s+it)=
 \sum_\rho m_\rho \frac{s-\beta}{(s-\beta)^2+(t-\gamma)^2}.
$$

In the centered product, reflection cancels the real regularizers and makes the constant purely imaginary after any central zero is removed. The series of real parts is absolutely convergent locally away from the poles.

Since $V_\beta=0$ for $\beta>1/2$, reflection gives the same on the left. Integrating the even kernel in $t-\gamma$ therefore leaves precisely the critical-line terms. Both resulting sides are real analytic in the real variable $s>1/2$. For the left use the partial mass bound and the regular completion terms, and for the right use local normal convergence of the critical-line kernels. Uniqueness extends their equality throughout this interval, without evaluating the original integrand through a pole. Thus, with $\mathcal P_a(t)=a/(\pi(a^2+t^2))$,

$$
 P_X(f)=\sum_{\Re\rho=1/2}m_\rho(\mathcal P_a*f)(\gamma)
       +O_{\chi,f}((1+\log X)^{5/2}e^{-\sqrt{\log X}}).
$$

The Poisson approximate identity and the summable bound $O_f((1+\gamma^2)^{-1})$ for distant ordinates prove (2). Convergence implies boundedness, which implies subpower growth. Equation (1) completes the equivalences.

## Provenance and scope

The calculation uses the [arithmetic response](https://github.com/randogelist/attack-on-stokes/blob/6c166c41ff46cc954cdd80314c9c3cc19566f333/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeArithmetic.lean#L23-L66), [normalization](https://github.com/randogelist/attack-on-stokes/blob/6c166c41ff46cc954cdd80314c9c3cc19566f333/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeResponse.lean#L14-L20) and [compact prime statistic](https://github.com/randogelist/attack-on-stokes/blob/6c166c41ff46cc954cdd80314c9c3cc19566f333/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeReconstruction.lean#L17-L27) from the project. Its new step relative to the branch's half-grid argument is the contour separation of the real parts after averaging. The argument requires no inversion of the test's Fourier transform.

Classical inputs include the fixed-modulus zero-density estimate for Dirichlet functions, their functional equations, the unit-height zero count and the local partial-fraction bound. Standard background is in Davenport, *Multiplicative Number Theory*, and Montgomery, *Topics in Multiplicative Number Theory*. The formula is an on-paper result for review. It does not assert an unconditional bound on the original sequence or a Lean verification.
