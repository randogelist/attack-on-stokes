# The mass bound and the Perron limit

Under RH write the zeros as $\rho=1/2+it$, with each occurrence indexed by its analytic multiplicity. For the centered pullback $X(z)=\xi(1/2+iz)$, the [project factorization](https://github.com/randogelist/attack-on-stokes/blob/99621cb01b4aa5ad839884cd2423d0fb6182b8d5/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/hvr-resolvent-4330-v1/project/src/RiemannHypothesis/Xi/UnconditionalLagariasEquivalence.lean) gives $X(z)=c z^a \prod_i E_1(z/t_i)$ with $a$ the possible central multiplicity. For real nonzero $t$ the exponential correction in $E_1(-iu/t)$ has modulus one. Hence

$$
\frac{|E_1(-3i/(2t))|^2}{|E_1(-i/(2t))|^2}
=1+\frac{2}{t^2+1/4}.
$$

For every finite set $S$ of occurrences, first compare products over finite supersets and then pass to the limit. The calculation in `XiProduct.lean` uses multiplication throughout and avoids dividing by an infinite product. It gives

$$
9^a\left(1+2\sum_{i\in S}\frac1{t_i^2+1/4}\right)
\le \frac{|\xi(2)|^2}{|\xi(1)|^2}
=\frac{\pi^2}{9}<\frac{11}{10}.
$$

Taking $S=\varnothing$ rules out a central zero. The same inequality then bounds the finite sum by $1/20$. `Occurrence.lean` embeds each conductor-one box, repeating every zero according to its [exact analytic order](https://github.com/randogelist/attack-on-stokes/blob/99621cb01b4aa5ad839884cd2423d0fb6182b8d5/LeanCutout/Library/AHVR-4330-v6/file_0000000074588243b694003a9dc7fac8-v1/dependencies/hvr-resolvent-4330-v1/project/src/RiemannHypothesis/Xi/ZetaMultiplicityBridge.lean). This proves the required mass bound on the RH side of the implication, where it is used. It does not assert an unconditional Lean proof of `XiMass`.

## How the integer heights recover the tent formula

Write $\Delta^2 f(n)=f(n+2)-2f(n+1)+f(n)$. Let $P(n)=\sum_{a\le n}(n-a)\Lambda(a)$ and define

$$
\begin{aligned}
V_T(n)&=\frac1{2\pi}\int_{-T}^T
   -\frac{\zeta'(2+it)}{\zeta(2+it)}
   \frac{n^{3+it}}{(2+it)(3+it)}\,dt,\\
Z_T(n)&=\sum_{|\Im\rho|<T}d_\rho\Re\frac{n^{1+\rho}}{\rho(1+\rho)},\\
U_k(n)&=\sum_{j=1}^k\frac{n^{1-2j}}{2j(2j-1)},\\
D_k(n)&=\Re V_{k+2}(n)-n^2/2+Z_{k+2}(n)+U_k(n).
\end{aligned}
$$

Here $\rho$ ranges over the nontrivial zeros with distinct locations and $d_\rho$ records multiplicity. The proposition `CofinalTentShift` means

$$
\forall n\ge1\ \forall\varepsilon>0\ \forall L\in\mathbb N\
\exists k\ge L,\quad |\Delta^2 D_k(n)|<\varepsilon.
$$

The draft establishes convergence separately for each contribution. The [truncated Perron kernel](https://github.com/randogelist/attack-on-stokes/blob/99621cb01b4aa5ad839884cd2423d0fb6182b8d5/LeanCutout/AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TruncatedPerronPsi.lean) on lines 2 and 3 gives the weight $(n-a)_+$. The common boundary value cancels at $a=n$. Domination by a constant times $\Lambda(a)n^3/a^2$ allows passage through the sum. Thus $V_T(n)\to P(n)$. The project's [uniform zero mass bound](https://github.com/randogelist/attack-on-stokes/blob/99621cb01b4aa5ad839884cd2423d0fb6182b8d5/rh-red/RHRed/Mass.lean) with an unspecified constant suffices for convergence of $Z_T(n)$ even before using RH. A telescoping bound gives $0\le U(n)\le1$.

Consequently the limit of the second differences vanishes if and only if

$$
\Lambda(n+1)=1-\Delta^2 Z(n)-\Delta^2 U(n)\quad(n\ge1).
$$

This is `TentFormula`. Its second differences imply $P(n)=n^2/2-cn-Z(n)+b-U(n)$ for two common constants. The initial values $P(1)=P(2)=0$ give $b=1+2Z(1)-Z(2)+2U(1)-U(2)$. Under RH, $|Z(n)|\le n\sqrt n/20$, so $-1\le b\le4$ and $|b-U(n)|\le4$. This recovers the finite-height `TruncatedPrimitive` on the required side of the implication. No numerical evaluation of $\zeta'(-1)/\zeta(-1)$ is needed.

See [CONTOUR.md](CONTOUR.md) for the contour derivation of this identity, [SHARP.md](SHARP.md) for the discrete prime-power estimate and the finite checks, and [DERIVATION.md](DERIVATION.md) for the original variable-constant formulation.
