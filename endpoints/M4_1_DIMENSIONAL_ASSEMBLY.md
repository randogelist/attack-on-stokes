# M4.1 in every finite dimension

**GGH_NATIVE_STOKES_HILBERT.** Fix an integer $n\ge2$, a viscosity $\nu>0$ and a finite time $T>0$. On either $\mathbb T^n=(\mathbb R/\mathbb Z)^n$ or $\mathbb R^n$, the initial velocity and Stokes forcing are Hilbert coordinates for the actual velocity trajectory. The linear result holds at every real Sobolev order $s$. The dimensional extension of the project's critical-order statement takes $s=n/2-1$.

## Spaces and coordinate map

Use the physical Fourier symbol $\lambda(\xi)=4\pi^2|\xi|^2$. Write $m=\delta+\lambda$ and let $H_j$ have squared norm $\int m^j|\widehat u|^2\,d\mu$ for each real $j$. The following choices fix the meaning of the norms throughout.

| Domain | Frequency measure | $\delta$ | $H_j$ |
| --- | --- | ---: | --- |
| Unit $\mathbb T^n$, mean zero | Counting measure on $\mathbb Z^n\setminus\{0\}$ | $0$ | Homogeneous $\dot H^j_{\sigma,0}$ |
| Unit $\mathbb T^n$, mean zero | Same counting measure | $1$ | Inhomogeneous $H^j_{\sigma,0}$ |
| $\mathbb R^n$ | Lebesgue measure on $\mathbb R^n$ | $1$ | Inhomogeneous $H^j_\sigma$ |

These are real Hilbert spaces of solenoidal vector distributions. In Fourier coordinates reality means $\widehat u(-\xi)=\overline{\widehat u(\xi)}$, and solenoidality means $\xi\cdot\widehat u(\xi)=0$ almost everywhere. Multiplication by $m^{j/2}$ identifies the weighted space with ordinary vector-valued $L^2$. Conjugate reflection is a real-linear isometry and the pointwise orthogonal projection $P(\xi)=I-\xi\otimes\xi/|\xi|^2$ is a contraction. They commute with the weight and with each other, so their common fixed space is closed and complete. Set $P(0)=I$ in the Euclidean case. The weights and their reciprocals have at most polynomial growth on the retained frequencies. Each Fourier representative therefore defines a tempered distribution, and local integrability makes the Fourier transversality condition equivalent to distributional divergence zero. On these spaces $A=-\mathbb P\Delta$ has symbol $\lambda$.

Define the trajectory space using the weak time derivative, with its usual intersection topology,
$$
X_T^s=H^1(0,T;H_{s-1})\cap L^2(0,T;H_{s+1}).
$$
Every member has a unique representative in $C([0,T];H_s)$. Equip $X_T^s$ with the Stokes graph norm and the coordinate sum with its weighted Hilbert norm,
$$
\|u\|_G^2=\|u(0)\|_s^2+\nu^{-1}\|u'+\nu Au\|_{L^2H_{s-1}}^2,
\qquad
\|(a,f)\|_Y^2=\|a\|_s^2+\nu^{-1}\|f\|_{L^2H_{s-1}}^2 .
$$
Here and below $L^2H_j$ means $L^2(0,T;H_j)$. Then
$$
\boxed{S_\nu:X_T^s\longrightarrow H_s\oplus L^2H_{s-1},
\qquad S_\nu u=(u(0),u'+\nu Au)}
$$
is a real-linear surjective isometry for these norms. The graph norm is equivalent to the usual intersection norm. The inverse is the physical Stokes solution
$$
u(t)=e^{-\nu tA}a+\int_0^t e^{-\nu(t-q)A}f(q)\,dq .
$$
The integral is a Bochner integral in $H_{s-1}$. The construction below gives its stronger $H_s$ trace.

## 1. Construct the trace before solving the equation

Let $P_R$ denote the spectral cutoff $\mathbf 1_{\lambda\le R}$, and take an arbitrary $w\in X_T^s$. On a bounded band the three Sobolev norms are equivalent, so $P_Rw$ is absolutely continuous in $H_s$. For a difference $z=(P_R-P_S)w$ the Hilbert-space chain rule gives, almost everywhere,
$$
\frac{d}{dt}\|z\|_s^2
=2\operatorname{Re}\langle z',(\delta I+A)z\rangle_{s-1}.
$$
Integrate between a base time and $t$, bound the absolute integral by Cauchy–Schwarz, and average the base time over $[0,T]$. This gives
$$
\sup_{t\le T}\|z(t)\|_s^2
\le T^{-1}\|z\|_{L^2H_s}^2
   +2\|z'\|_{L^2H_{s-1}}\|z\|_{L^2H_{s+1}}.
$$
Since $m\ge1$ in all three cases, spectral tails tend to zero in every norm on the right. Thus $P_Rw$ converges uniformly in $H_s$ to a continuous representative of $w$. Equality almost everywhere determines that representative uniquely. The same estimate for $P_Rw$ yields boundedness of the trace in the intersection norm. This is the Fourier-cutoff proof of the Hilbert-triple continuity lemma.

## 2. Solve on a band and identify the unshifted energy

For input $(a,f)$ and band $P_R$, insert $(P_Ra,P_Rf)$ into the displayed inverse. On the band, $A$ is bounded, $P_Rf$ is Bochner integrable in time and the integrating-factor primitive is absolutely continuous. Its derivative gives $u_R'=P_R f-\nu Au_R$ almost everywhere, with $u_R(0)=P_Ra$. This works on a Euclidean band of positive measure, whose range is infinite dimensional. All multipliers preserve reality and transversality.

For a band solution suppress $R$ and write $E_j(t)=\|u(t)\|_j^2$,
$$
K(t)=\|A^{1/2}u(t)\|_{s-1}^2=E_s(t)-\delta E_{s-1}(t),
\qquad G_t=E_s(0)+\nu^{-1}\int_0^t\|f(q)\|_{s-1}^2\,dq .
$$
Expand $\|u'+\nu Au\|_{s-1}^2$. The cross term is $\nu K'(t)$, which yields the unshifted identity
$$
\boxed{
K(t)+\nu^{-1}\int_0^t\|u'\|_{s-1}^2
     +\nu\int_0^t\|Au\|_{s-1}^2
=G_t-\delta E_{s-1}(0).}
$$
In particular $\nu^{-1}\|u'\|_{L^2H_{s-1}}^2\le G_T$ uniformly in dimension, order and horizon.

To recover the low frequencies, write $u(t)=u(0)+\int_0^t u'(q)\,dq$ in $H_{s-1}$. Weighted Cauchy–Schwarz gives
$$
\delta E_{s-1}(t)\le (1+\delta\nu t)
\left(\delta E_{s-1}(0)+\nu^{-1}\int_0^t\|u'\|_{s-1}^2\right).
$$
Adding $K(t)$ and applying the identity proves $E_s(t)\le (1+\delta\nu t)G_t$. Finally expand $m^2=(\lambda+\delta)^2$ to obtain
$\|u\|_{s+1}^2=\|Au\|_{s-1}^2+2\delta E_s-\delta^2 E_{s-1}$.
Integrating the trace bound yields
$$
\boxed{
\sup_{t\le T}\|u(t)\|_s^2\le(1+\delta\nu T)G_T,\qquad
\nu^{-1}\|u'\|_{L^2H_{s-1}}^2+
\nu\|u\|_{L^2H_{s+1}}^2\le(1+\delta\nu T)^2 G_T .}
$$

## 3. Pass to the physical limit and prove surjectivity

Apply both bounds to the difference of two band solutions. The input tails converge to zero in $Y$. The velocities are Cauchy in $C([0,T];H_s)$ and $L^2H_{s+1}$, and their derivatives are Cauchy in $L^2H_{s-1}$. The two velocity limits agree in $L^2H_{s-1}$. Testing the derivative against smooth compactly supported time functions identifies its limit with the weak derivative of $u$. Boundedness of $A:H_{s+1}\to H_{s-1}$ passes the equation to the limit. Uniform trace convergence gives $u(0)=a$. Closedness preserves reality and solenoidality. The contraction of $e^{-\nu tA}$ on $H_{s-1}$ and $L^2_t\hookrightarrow L^1_t$ on the finite interval identify the limit with the stated Duhamel formula. Strong convergence passes the unshifted identity and bounds to every $t$.

For uniqueness, project the difference of two solutions with equal coordinates onto a bounded band. Its integrating-factor primitive has derivative zero and initial value zero. Let $R\to\infty$ to conclude equality in $X_T^s$. This proves bijectivity. The two displayed norms make $S_\nu$ an isometry, hence $X_T^s$ is complete. Trace boundedness and boundedness of $A$ control the graph norm by the intersection norm. The estimates in section 2 give the converse. Any downstream assertion involving adjoints or Gram operators still uses the metric chosen for that assertion.

## 4. What changes with the domain

**Mean-zero unit torus.** At $\delta=0$ the unshifted identity takes the exact homogeneous form
$$
\|u(t)\|_{\dot H^s}^2
+\nu^{-1}\int_0^t\|u'\|_{\dot H^{s-1}}^2
+\nu\int_0^t\|u\|_{\dot H^{s+1}}^2=G_t.
$$
At the critical order $s=n/2-1$, taking $n=3$ gives the original $\dot H^{1/2}_{\sigma,0}$ theorem. In the inhomogeneous torus norm the spectral gap $\lambda\ge4\pi^2$ also gives horizon-independent estimates. Indeed,
$\frac{d}{dt}E_s\le\nu^{-1}\|f\|_{s-1}^2$ by Young's inequality, since $m=1+\lambda\le2\lambda$. Also $m/\lambda\le1+(4\pi^2)^{-1}$ bounds the full smoothing norm by the $Au$ term. Consequently the trace constant is one and $\nu\|u\|_{L^2H_{s+1}}^2\le(1+(4\pi^2)^{-1})^2G_T$.

**Euclidean space.** At each $0\le t\le T$ the squared operator norm of $(a,f)\mapsto u(t)$ is exactly $1+\nu t$. To see the lower bound, take a real, even, smooth Fourier cutoff on $\varepsilon/2<|\xi|<\varepsilon$ times $P(\xi)e_1$, normalized to give $\|a_\varepsilon\|_s=1$. This gives a nonzero transverse field for $n\ge2$. Set $f_\varepsilon(q)=\nu a_\varepsilon$ on $[0,t]$ and zero afterward. Then $\|a_\varepsilon\|_{s-1}^2\to1$ and $G_T\to1+\nu t$. On the shrinking annulus the Duhamel multiplier at time $t$ converges uniformly to $1+\nu t$. Thus $\|u_\varepsilon(t)\|_s^2/G_T\to1+\nu t$, matching section 2. The example uses finite-energy data at positive frequencies.

## Formalization status

This is a B-Tier derivation of the full linear bridge. The companion Lean source constructs real coefficient trajectories for arbitrary finite periodic lattice cutoffs from continuous forcing and supplies the finite integrated square identity. It reuses the scalar mode constructor from the spine and the unit-period lattice and eigenvalue from the Modified-NSE cutout. The candidate has been inspected statically. Its project imports resolve with the repository root, `LeanCutout/Library/Modified-NSE-4330-v2.25/src` and `LeanCutout/Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/_vendor` as source roots. The mathlib imports use the project foundation. Native real solenoidal reconstruction, Euclidean Bochner bands, the strong trace and the infinite-dimensional isometry still require Lean proofs. M4.2 has a separate nonlinear product estimate. [Periodic cutoff candidate](../Spine/M04/PeriodicStokesCutoff.lean) · [Dimensional implementation index](WR05C_ALL_DIMENSIONAL_LINEAR_INDEX.md) · [Periodic critical-order index](WR05C_PERIODIC_NATIVE_INDEX.md) · [M4.2 response dossier](M4_2_NATIVE_RESPONSE_B_TIER.md)
