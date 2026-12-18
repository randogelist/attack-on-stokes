# P-admission: OZI value specialization

## 1. Purpose

This file fixes the meaning of P-admission in this specialization and prevents accidental identification with the existing derivative-index OZDI functional.

The terminal object here is the sequence of values
[
Z_k=\zeta(2k+3),\quad k\geq0.
]

For a finite nonconstant (F\in\mathbb Q[X_0,\ldots,X_r]), put
[
\alpha_F=F(Z_0,\ldots,Z_r).
]

## 2. Value-only KINGS admission

For (L\geq2), define
[
D_{F,L}(s)=
\phi(L)\sum_{p\equiv1\pmod L}
(\log p)e^{2\pi i\alpha_F(p-1)}p^{-s},
\qquad \Re s>1.
]

Define
[
\boxed{
\operatorname{PAdm}_{\rm K}(F):
\quad
\forall J\geq2\ \exists j\geq J:
\lim_{\sigma\downarrow1}
(\sigma-1)D_{F,j!}(\sigma)=0.
}
]

This is the P-admission condition used by the value-only KINGS receiver. It is a property of the polynomial observable and its factorial-cofinal twisted prime family.

The strong CX `CX_KGRH_POLYNOMIAL_STRONG_COFINAL` implies this condition.

## 3. Conditional receiver

If (\alpha_F=a/q\in\mathbb Q), choose a selected factorial (L=j!\) divisible by (q). Then for all (p\equiv1\pmod L), the phase is one, and PNT-AP gives
[
\lim_{\sigma\downarrow1}(\sigma-1)D_{F,L}(\sigma)=1,
]
contradicting P-admission.

Thus
[
\operatorname{PAdm}_{\rm K}(F)
\Longrightarrow
F(Z_0,\ldots,Z_r)\notin\mathbb Q.
]

Applying this to every nonconstant rational polynomial proves odd-zeta algebraic independence.

## 4. Relation to the canonical OZDI P-functional

The existing OZDI package uses a different object. For a finite-support polynomial in derivative variables
[
X_{k,m}\mapsto\zeta^{(m)}(2k+3),
]
it forms evaluated gradients (a_{k,m}(P)), coefficients
[
b_P(N)=\sum_{k,m}a_{k,m}(P)
\frac{(-\log(N+1))^m}{(N+1)^{2k+3}},
]
and
[
H_P(z)=\sum_{N\geq0}\frac{b_P(N)}{1-z/(N+1)^2}.
]

That canonical functional is owned by
`BKQRH_OZI/CX_01_OZDI/Spine/S03_LocalFunctional.lean`
and its boundary-recovery chain.

The current value-only KINGS admission is **not definitionally this functional**. In particular:

- (H_P) is a square-pole transform of the evaluated polynomial gradient;
- (D_{F,L}) is a factorial-progression prime Dirichlet series with phase (F(Z)(p-1));
- no exact transform, coefficient identity, or equivalence between them is currently proved.

The new specialization can use KINGS admission directly as its conditional receiver. A future adapter may connect it to the canonical (H_P), but such an adapter is not smuggled into the current proof.

## 5. Logical status

The universal weak value-only admission condition is target-equivalent to algebraic independence when the classical prime equidistribution theorem for irrational linear phases over primes is admitted. The strong polynomial KGRH CX is a sufficient stronger input.

This logical equivalence does not make the CX a proof: its analytic continuation assertion remains conjectural.
