# P-Admission OZI specialization — proof spine

## 0. Locked target

Let
[
Z_k=\zeta(2k+3),\qquad k\in\mathbb N.
]

The target is
[
\boxed{\operatorname{AlgInd}_{\mathbb Q}\{Z_k:k\geq0\}.}
]

Equivalently, for every finite (r) and every nonzero
(F\in\mathbb Q[X_0,\ldots,X_r]),
[
F(Z_0,\ldots,Z_r)\neq0.
]

This is algebraic independence of the values, not the existing stronger-indexed OZDI target for all derivatives.

## 1. Apéry spectral state — exact representation

Take
[
\mathcal H_A=\ell^2(\mathbb N),\qquad
u(n)=n^{-3/2},\qquad
(Tf)(n)=n^{-2}f(n).
]

Then (T) is positive, self-adjoint, compact and trace class, and
[
\|u\|^2=\zeta(3).
]

For every (k\geq0),
[
\boxed{Z_k=\langle T^ku,u\rangle.}
]

The associated finite positive measure is
[
\mu_A=\sum_{n\geq1}n^{-3}\delta_{1/n^2},
qquad
Z_k=\int_0^1t^k\,d\mu_A(t).
]

For finite (d), the Hankel Gram matrix
[
G_d(i,j)=\zeta(2i+2j+3),\quad 0\leq i,j<d,
]
is strictly positive definite: for (c\neq0),
[
c^*G_dc=\int_0^1\left|\sum_{j<d}c_jt^j\right|^2d\mu_A(t)>0.
]

This is a positive spectral representation. It does **not** by itself imply algebraic independence.

## 2. Polynomial observable

For finite (r\) and
(F\in\mathbb Q[X_0,\ldots,X_r]), define
[
\alpha_F:=F(Z_0,\ldots,Z_r).
]

In the Apéry state,
[
\alpha_F=
F(\langle u,u\rangle,
\langle Tu,u\rangle,\ldots,
\langle T^ru,u\rangle).
]

The algebraic-independence target says every nonzero such (F) has
(alpha_F\neq0).

## 2A. Tensor lift of polynomial observables and exact KINGS phase

For a finite polynomial (F=\sum_\alpha c_\alpha X^\alpha), group monomials by total degree. On the finite graded space
[
\mathfrak H_F=\bigoplus_{d=0}^{D}\mathcal H_A^{\otimes d},
\qquad
\Omega_F=\bigoplus_{d=0}^{D}u^{\otimes d},
]
let (A_F) be the block-diagonal operator whose degree-(d) block is the sum of tensor monomial operators
(T^{k_1}\otimes\cdots\otimes T^{k_d}), with coefficients (c_\alpha). For real rational coefficients, (A_F) is bounded self-adjoint, and
[
\alpha_F=F(Z_0,\ldots,Z_r)=\langle A_F\Omega_F,\Omega_F\rangle.
]

The ordinary spectral identity
[
e^{it\langle A_F\Omega_F,\Omega_F\rangle}
=\langle e^{itA_F}\Omega_F,\Omega_F\rangle
]
is not valid in general. Instead define the tensor-exponential readout
[
\mathfrak E_F(n)=\sum_{\ell=0}^{\infty}
\frac{(2\pi i n)^\ell}{\ell!}
\langle A_F^{\otimes\ell}\Omega_F^{\otimes\ell},
\Omega_F^{\otimes\ell}\rangle.
]
The tensor-product identity makes the \\(\ell\\)-th matrix element equal to \\(\alpha_F^\ell\\), so
[
\boxed{\mathfrak E_F(n)=e^{2\pi i n\alpha_F}.}
]
In particular, \\(\mathfrak E_F(p-1)\\) is exactly the KINGS phase. This is an exact scalar tensor-moment expansion, not an ordinary spectral matrix coefficient.

The exact finite tensor lift and phase identity are recorded in [TENSOR_PHASE_LIFT.md](TENSOR_PHASE_LIFT.md). They do not prove zero-free continuation. The remaining analytic issue is to exploit this expansion inside the prime Dirichlet series without unjustified interchange of the infinite tensor-exponential series and prime summation.

## 3. Polynomial KINGS prime product

For (L\geq2), initially on (\Re s>1), define
[
\mathscr K_{F,L}(s)
=
\exp\left(
\phi(L)
\sum_{\substack{p\ {m prime}\\p\equiv1\pmod L}}
e^{2\pi i\alpha_F(p-1)}p^{-s}
\right).
]

Its logarithmic derivative is
[
D_{F,L}(s)
=
-\frac{\mathscr K'_{F,L}(s)}{\mathscr K_{F,L}(s)}
=
\phi(L)
\sum_{p\equiv1\pmod L}
(\log p)e^{2\pi i\alpha_F(p-1)}p^{-s}.
]

Absolute and locally uniform convergence on (\Re s>1) justifies the initial definition and differentiation.

## 4. Stage C₀ — strong polynomial KGRH zero-free cofinality

The literal CX is cofinal existence of a holomorphic, zero-free continuation of the actual KINGS product to Re(s)>1/2. Its Lean interface is `StrongKGRHZeroFreeCofinal`.

The letters are schematic, not a fixed number of stages. We split the former C-stage because zero-free continuation and the analytic boundary adapter are distinct obligations.

## 4A. Stage C₁ — analytic upgrade

Each C₀ continuation witness also carries the initial KINGS analytic certificate: the actual prime series is locally uniformly convergent, the initial product is holomorphic, and its logarithmic derivative is the intended Dirichlet series.

Let \(H\) be the zero-free continuation and \(K\) the initial product. On \(\Re s>1\), \(H=K\), so \(H'=K'\). The initial identity gives
\[
D_{F,L}(s)=-K'(s)/K(s)=-H'(s)/H(s).
\]
Since \(H\) is holomorphic and nowhere zero on \(\Re s>1/2\), the function \(-H'/H\) is holomorphic throughout that half-plane, including at \(s=1\). This constructs the C₁ continued logarithmic derivative and proves C₀ → C₁ on paper.

The Lean source currently exposes this construction as \`StrongKGRHAnalyticUpgrade\`; the analytic quotient/derivative bridge remains to be kernel-checked. It is not a second conjectural input.


## 5. Stage C₁ implies Stage B — weak polynomial KINGS cofinality

For each selected modulus, the C₁ certificate supplies a continued logarithmic derivative analytic at (s=1) and equal to the initial KINGS Dirichlet series for real (s>1). Restricting that analytic function to the real axis and multiplying by ((\sigma-1)) gives
[
\lim_{\sigma\downarrow1}(\sigma-1)D_{F,L}(\sigma)=0.
]

Define the value-only weak admission condition
[
\operatorname{PAdm}_{\rm K}(F):
\quad
\forall J\geq2\ \exists j\geq J:
\lim_{\sigma\downarrow1}(\sigma-1)D_{F,j!}(\sigma)=0.
]

Thus
[
\text{strong polynomial KGRH cofinality}
\Longrightarrow
\forall F\neq\text{constant},\ \operatorname{PAdm}_{\rm K}(F).
]

## 6. Stage B implies Stage A₀ — universal polynomial-observable irrationality

For a fixed nonconstant (F), suppose (\alpha_F=a/q\in\mathbb Q) in lowest terms. Choose (J\geq\max(2,q)) in the cofinal admission quantifier, and let (j\geq J) be the selected index. Then (q\mid j!). With (L=j!), every prime (p\equiv1\pmod L) satisfies
[
e^{2\pi i(a/q)(p-1)}=1.
]
Consequently the normalized Abelian limit is (1) by the fixed-modulus PNT-AP, contradicting the selected zero limit from Stage B. Thus
[
\boxed{\forall F\text{ nonconstant},\quad F(Z_0,\ldots,Z_r)\notin\mathbb Q.}
]
Call this Stage (A_0): universal irrationality of polynomial observables.

## 7. Stage A₀ implies Stage A₁ — universal polynomial-observable transcendence

Suppose (\alpha_F=F(Z_0,\ldots,Z_r)) is algebraic. Let (G\in\mathbb Q[Y]) be its nonzero minimal polynomial. Since (F) is nonconstant, (H=G\circ F) is nonconstant; and
[
H(Z_0,\ldots,Z_r)=G(\alpha_F)=0\in\mathbb Q.
]
Applying Stage (A_0) to (H) says this value is irrational, a contradiction. Therefore
[
\boxed{\forall F\text{ nonconstant},\quad F(Z_0,\ldots,Z_r)
\text{ is transcendental}.}
]
Call this Stage (A_1).

## 7A. Stage A₁ implies OZI — algebraic independence

If a nonzero polynomial relation (P(Z_0,\ldots,Z_r)=0) existed, (P) could not be a nonzero constant. Stage (A_1) would make (P(Z_0,\ldots,Z_r)) transcendental, contradicting its value zero. Hence OZI follows.

Conversely, OZI implies Stage (A_1): if a nonconstant (F) evaluated to an algebraic number (\alpha), composing with the minimal polynomial (G\) of (\alpha) would produce a nonzero nonconstant rational polynomial (G\circ F) vanishing on the odd-zeta tuple. Thus Stage (A_1\iff\mathrm{OZI}).

## 8. Critical distinction: two P-functionals

The canonical derivative-index OZDI functional in
`BKQRH_OZI/CX_01_OZDI/Spine/S03_LocalFunctional.lean`
is built from
[
b_P(N)=\sum_{k,m}a_{k,m}(P)
\frac{(-\log(N+1))^m}{(N+1)^{2k+3}},
quad
H_P(z)=\sum_{N\geq0}\frac{b_P(N)}{1-z/(N+1)^2}.
]

This folder's `PAdm_K(F)` is instead a factorial-cofinal Abelian condition on a polynomially twisted prime product. They are distinct analytic objects.

No identity
[
H_P\equiv0
\quad\Longleftrightarrow\quad
\operatorname{PAdm}_{\rm K}(P)
]
is asserted. Establishing an adapter between them would be an optional further bridge. It is not required for the conditional KINGS-to-value-algebraic-independence receiver.

## 9. Evidence boundary

- Apéry moment representation, operator formulas, positivity and the finite conditional receiver: on-paper derivations in this research spine.
- Strong polynomial KGRH cofinality: explicit CX, unproved.
- Derivation of that CX from Apéry/SOLOBOLO/HVR: one principal WX frontier.
- No Lean source or compilation is claimed by this documentation.
- Existing native evidence for the derivative-index OZDI receiver applies only to its exact historical source commit and target; it does not certify this new value-only specialization.
