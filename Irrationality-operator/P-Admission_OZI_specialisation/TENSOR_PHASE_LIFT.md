# Tensor-exponential phase lift for polynomial KINGS observables

Status: exact on-paper representation; no prime zero-free conclusion.  
Role: intermediate analytic representation between the Apéry polynomial observable and the KINGS prime phase.

## 1. Finite tensor representation of a polynomial observable

Let
[
\mathcal H_A=\ell^2(\mathbb N),\qquad
u(n)=n^{-3/2},\qquad (Tf)(n)=n^{-2}f(n).
]
Then
[
Z_k=\zeta(2k+3)=\langle T^ku,u\rangle.
]

Write a finite polynomial as
[
F(X_0,\ldots,X_r)=\sum_{\alpha}c_\alpha X^\alpha,
]
where (\alpha=(\alpha_0,\ldots,\alpha_r)\in\mathbb N^{r+1}),
(|\alpha|=d), and
(X^\alpha=\prod_{k=0}^rX_k^{\alpha_k}).

For each degree (d\), choose a fixed ordered list
(k_1,\ldots,k_d) containing (k) exactly (\alpha_k) times. Put
[
U_d=u^{\otimes d},\qquad
T_\alpha=T^{k_1}\otimes\cdots\otimes T^{k_d}.
]
Then
[
\langle T_\alpha U_d,U_d\rangle
=\prod_{j=1}^d\langle T^{k_j}u,u\rangle
=\prod_{k=0}^rZ_k^{\alpha_k}.
]

Group monomials by total degree. Define the finite graded Hilbert space
[
\mathfrak H_F=\bigoplus_{d=0}^{D}\mathcal H_A^{\otimes d},
]
with (\mathcal H_A^{\otimes0}=\mathbb C), and
[
\Omega_F=\bigoplus_{d=0}^{D}U_d.
]
For each (d), let
[
A_{F,d}=\sum_{|\alpha|=d}c_\alpha T_\alpha,
qquad
A_F=\bigoplus_{d=0}^{D}A_{F,d}.
]
For rational real coefficients, (A_F) is bounded and self-adjoint. The finite direct sum vector (\Omega_F) belongs to (\mathfrak H_F). The degree-zero block represents the constant term.

We obtain the exact identity
[
\boxed{
\alpha_F:=F(Z_0,\ldots,Z_r)
=\langle A_F\Omega_F,\Omega_F\rangle.
}
]

No algebraic independence or nonvanishing is used.

## 2. Why the ordinary spectral exponential is not the required phase

In general,
[
e^{it\langle A_F\Omega_F,\Omega_F\rangle}
\neq
\langle e^{itA_F}\Omega_F,\Omega_F\rangle.
]
The right-hand side is the characteristic function of the spectral measure of (A_F) in the state (\Omega_F); the left-hand side is the exponential of its first moment. Equality would require an additional concentration/eigenvector condition and is not assumed.

## 3. Exact tensor-exponential readout

For each integer (n\geq0), define the scalar tensor-exponential readout
[
\mathfrak E_{F}(n)
:=
\sum_{\ell=0}^{\infty}
\frac{(2\pi i n)^\ell}{\ell!}
\left\langle
A_F^{\otimes\ell}\Omega_F^{\otimes\ell},
\Omega_F^{\otimes\ell}
\right\rangle,
]
where the degree-zero tensor term is (1).

By the tensor-product inner-product identity,
[
\left\langle
A_F^{\otimes\ell}\Omega_F^{\otimes\ell},
\Omega_F^{\otimes\ell}
\right\rangle
=
\langle A_F\Omega_F,\Omega_F\rangle^\ell
=\alpha_F^\ell.
]
Therefore the series is absolutely convergent and
[
\boxed{
\mathfrak E_F(n)
=\sum_{\ell=0}^{\infty}\frac{(2\pi i n\alpha_F)^\ell}{\ell!}
=e^{2\pi i n\alpha_F}.
}
]

In particular, at (n=p-1), this is exactly the KINGS phase
(e^{2\pi i\alpha_F(p-1)}).

This is a tensor-moment series, not the ordinary matrix coefficient
(\langle e^{2\pi i nA_F}\Omega_F,\Omega_F\rangle). That distinction must remain explicit.

## 4. Exact insertion into the KINGS Dirichlet series

For (\Re s>1), define
[
D_{F,L}(s)=\phi(L)
\sum_{p\equiv1\pmod L}
(\log p)\,\mathfrak E_F(p-1)\,p^{-s}.
]
The tensor-exponential identity gives exactly the previously defined polynomial KINGS logarithmic derivative:
[
D_{F,L}(s)=\phi(L)
\sum_{p\equiv1\pmod L}
(\log p)e^{2\pi i\alpha_F(p-1)}p^{-s}.
]

Thus the phase itself has an exact tensor-moment realization. This does **not** establish analytic continuation, zero-freeness, cancellation, or factorial cofinality.

## 5. Correct status of the bridge

- Finite tensor representation (F(Z)=\langle A_F\Omega_F,\Omega_F\rangle): derived.
- Tensor-exponential readout equals the scalar KINGS phase: derived by the exponential series.
- Identification with an ordinary spectral matrix coefficient: false in general; not claimed.
- Zero-free continuation of the resulting prime Dirichlet exponential: open.
- Cofinal factorial selection for every polynomial (F): open.

The next unresolved analytic task is to exploit this exact tensor-moment expansion inside the prime Dirichlet series while controlling the infinite exponential expansion and its prime summation. No interchange of the (ell)-sum with the prime sum is asserted without a uniform absolute-convergence argument.
