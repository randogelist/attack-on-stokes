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

## 4. Outer stage C — strong polynomial KGRH cofinality

The letters C, B and A are schematic labels for successive layers, not a fixed count of intermediate lemmas. The actual spine may insert additional named stages wherever a separate analytic or arithmetic implication deserves its own endpoint. In particular, the current C-to-B transition can be split into continuation, logarithmic-derivative regularity, and Abelian-limit lemmas.

## 5. Stage C implies Stage B — weak polynomial KINGS cofinality

If (\mathscr K_{F,L}) is holomorphic and zero-free on (\Re s>1/2), then its logarithmic derivative (D_{F,L}) is holomorphic near (s=1). Hence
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

## 6. Stage B implies Stage A — polynomial-observable transcendence

Suppose (\alpha_F=a/q\in\mathbb Q) in lowest terms, with (q\geq1).

Choose (j\geq J) from (\operatorname{PAdm}_{\rm K}(F)) with (q\mid j!), and put (L=j!). For every prime (p\equiv1\pmod L),
[
q\mid(p-1),\qquad
e^{2\pi i(a/q)(p-1)}=1.
]

Therefore
[
D_{F,L}(\sigma)
=
\phi(L)\sum_{p\equiv1\pmod L}
\frac{\log p}{p^\sigma}.
]

The prime number theorem in the fixed progression (1\pmod L), followed by its Abelian partial-summation consequence, gives
[
\lim_{\sigma\downarrow1}(\sigma-1)D_{F,L}(\sigma)=1.
]

This contradicts the selected weak admission limit (0). Therefore
[
\operatorname{PAdm}_{\rm K}(F)
\Longrightarrow
\alpha_F\notin\mathbb Q.
]

To obtain the full Stage A conclusion, suppose instead that (\\alpha_F) is any algebraic number. Let (G\\in\\mathbb Q[Y]) be its nonzero minimal polynomial. Since (F) is nonconstant, (H=G\\circ F) is also a nonconstant rational polynomial and (H(Z_0,\\ldots,Z_r)=0). Apply Stage B to (H): its selected phase is identically one, so fixed-modulus PNT-AP gives normalized limit one, contradicting the selected zero limit. Thus (\\alpha_F) is transcendental, not merely irrational.

In particular, if (F(Z_0,\\ldots,Z_r)=0), then (\\alpha_F) is algebraic, which is impossible. Hence
[
\boxed{
\text{CX\_KGRH\_POLYNOMIAL\_STRONG\_COFINAL}
\Longrightarrow
\operatorname{AlgInd}_{\mathbb Q}\{Z_k:k\geq0\}.
}
]

Only the fixed-modulus PNT-in-AP is needed for this forward conditional closure.

## 7. Stage A implies OZI — algebraic independence

For a fixed (F), if (\alpha_F) is irrational, Vinogradov's theorem for the linear phase (\alpha_F p) over primes gives cancellation. After restricting to (p\equiv1\pmod L) by finite additive Fourier inversion and applying partial summation,
[
\lim_{\sigma\downarrow1}(\sigma-1)D_{F,L}(\sigma)=0
]
for each fixed (L\geq2).

Algebraic independence implies every nonconstant rational polynomial value (F(Z_0,\ldots,Z_r)) is transcendental: if it were algebraic, composing (F) with its nonzero minimal polynomial would produce a polynomial relation among the (Z_k).

Thus, with the classical prime-polynomial equidistribution input, the universal weak admission condition is equivalent to odd-zeta algebraic independence. This converse is a calibration of logical strength; it is not needed to prove the conditional implication from strong CX.

## 7A. Stage A exact statement and proof of A -> OZI

Define
[
\operatorname{POT}(F):=
F(Z_0,\ldots,Z_r)\text{ is transcendental over }\mathbb Q
]
for every finite (r) and every nonconstant
(F\in\mathbb Q[X_0,\ldots,X_r]).

Stage A is the universal assertion (\forall r\,\forall F\text{ nonconstant},\operatorname{POT}(F)).

If a nonzero polynomial relation (P(Z_0,\ldots,Z_r)=0) existed, then (P) could not be a nonzero constant. Stage A would say (P(Z_0,\ldots,Z_r)) is transcendental, whereas it equals zero, a contradiction. Hence Stage A implies OZI.

Conversely, OZI implies Stage A: if a nonconstant (F) evaluated to an algebraic number (alpha), choose a nonzero minimal polynomial (G\in\mathbb Q[Y]) with (G(\alpha)=0). Then (G\circ F) is a nonzero nonconstant rational polynomial and ((G\circ F)(Z_0,\ldots,Z_r)=0), contradicting OZI. Thus Stage A is equivalent to OZI. This converse is a logical calibration, not an additional proof.

## 7B. Why Stage B yields transcendence, not merely irrationality

For a fixed (F), Stage B and the rational-phase PNT argument first exclude rational values. To exclude every algebraic value, suppose (alpha_F=F(Z_0,\ldots,Z_r)) is algebraic. Choose its minimal polynomial (G\in\mathbb Q[Y]). The composite (H=G\circ F) is nonconstant and satisfies (H(Z_0,\ldots,Z_r)=0). Stage B applies to (H). Its phase is identically one, so for every fixed modulus (L),
[
\lim_{\sigma\downarrow1}(\sigma-1)D_{H,L}(\sigma)=1
]
by PNT in the progression (1\pmod L), contradicting the selected zero limit supplied by Stage B. Therefore (alpha_F) is transcendental.

This composition step is essential. The direct rational-phase argument for (F) alone proves only irrationality of (F(Z)); it is the universal quantification over all nonconstant polynomial observables, applied to (G\circ F), that upgrades the conclusion to transcendence.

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
