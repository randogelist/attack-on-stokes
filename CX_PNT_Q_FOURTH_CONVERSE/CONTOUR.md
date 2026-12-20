# The moving rectangle

The draft in `CXFourthConverse/Contour/Spine` works with the integrated kernel first. Its two elementary residues determine the affine part of the formula. Neither constant needs a numerical evaluation.

## 1. The three moving sides

Write $D(s)=\zeta'(s)/\zeta(s)$ and $S(s)=D(s)+D(1-s)$. For $k\ge1$ put $L_k=-2k-\tfrac12$. Apply the conductor-one specialization of `GlobalTheory.GoodHeight.exists_height` at $k+2$. It gives $k+2\le H_k\le k+3$ such that $\zeta$ is nonzero and $|D(s)|\le C\log^2(k+2)$ for $-\tfrac12\le\Re s\le3$ and $|\Im s|=H_k$.

On $\Re s=-\tfrac12$, every zero is at distance at least $1/2$. The local logarithmic derivative formula and its multiplicity count give $|D(s)|\le A\log(|\Im s|+2)$ there. On $\Re s\ge3/2$, absolute convergence of the von Mangoldt series gives a constant bound $R$. These are the two estimates in `Location.lean`.

The functional equation and the gamma recurrence give

$$
(2\pi)^2\zeta(s-2)\zeta(1-s)
=-(s-1)(s-2)\zeta(s)\zeta(3-s).
$$

On the portions used in `Recurrence.lean` all factors used in logarithmic differentiation are nonzero. The two reflected arguments have derivative $-1$. Thus

$$
S(s-2)=S(s)+\frac1{s-1}+\frac1{s-2}.
$$

Translate the left side to the right by steps of two until it reaches $-1/2$. For the horizontal sides, stop upon entering $[-1/2,3/2]$. At a step from the window indexed by $j+1$ to the window indexed by $j$, the reciprocal terms have denominators of modulus at least $j+1$. On a horizontal side this follows from $H_k\ge k+2$. On the vertical side it follows from the real part $-2(j+1)-1/2$. Hence the added cost is at most twice the harmonic sum through $k$. The half-integer real parts avoid the negative even zeros, including at imaginary part zero.

With $\ell_k=\log(k+5)$, the bound in `Sweep.lean` and `Heights.lean` is

$$
 B_k=2(C\ell_k^2+A\ell_k)+2R+2(1+\ell_k),
 \qquad B_k/k\longrightarrow0.
$$

For fixed integer $n\ge1$ the integrand is
$$
 f_n(s)=-D(s)\frac{n^{s+1}}{s(s+1)}.
$$
Each moving side has length at most $8k$. Both denominator factors have modulus at least $k$, and $|n^{s+1}|\le n^3$. Thus each unnormalized integral is at most $8n^3B_k/k$ in modulus. This estimate includes $n=1$ and requires no uniformity in $n$.

## 2. Residue signs

The rectangle is traversed counterclockwise. For the bottom and top integrals $B,T$ use increasing real coordinates. For the right and left integrals $V,W$ use increasing imaginary coordinates. The [project rectangle theorem](https://github.com/randogelist/attack-on-stokes/blob/99621cb01b4aa5ad839884cd2423d0fb6182b8d5/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/BdIntEqZeroOfPrimitive.lean) gives

$$
 B-T+iV-iW=2\pi i\sum_p\operatorname{Res}_p f_n .
$$

Taking imaginary parts, the normalized right integral has real part equal to the real part of the residue sum plus $(\Im T-\Im B+\Re W)/(2\pi)$. This is `correction` in `Assembly.lean`.

| Location | Residue |
|---|---|
| $1$ | $n^2/2$ |
| $0$ | $-nD(0)$ |
| $-1$ | $D(-1)$ |
| Nontrivial zero $\rho$ of multiplicity $d_\rho$, $\lvert\Im\rho\rvert<H_k$ | $-d_\rho n^{\rho+1}/(\rho(\rho+1))$ |
| $-2j$, $1\le j\le k$ | $-n^{1-2j}/(2j(2j-1))$ |

`Local.lean` constructs the local analytic remainders. `Rectangle.lean` excludes poles on the boundary and accounts for every interior pole. `ResidueSum.lean` uses the conductor-one zero-order theorem for the simplicity of negative even zeros.

## 3. Returning to integer boxes

Write $P(n)=\sum_{a\le n}(n-a)\Lambda(a)$ and let $Z,U$ denote the limiting sums with the two minus signs in the final two rows removed. The Perron limit, convergence of both residue sums and the edge bounds now give

$$
 P(n)=\frac{n^2}{2}-n\Re D(0)-Z(n)+\Re D(-1)-U(n).
$$

The selected heights and the integer heights have the same limits by `chosenDefect_tendsto`. Only the selected heights need to avoid zeros. The second difference annihilates both affine terms. Since $\Delta^2P(n)=\Lambda(n+1)$, the draft obtains

$$
 \Lambda(n+1)=1-\Delta^2Z(n)-\Delta^2U(n).
$$

This yields `TentFormula`, then `CofinalTentShift` and the full limit along integer heights via the existing equivalences. RH enters later in the estimate of the zero sum.
