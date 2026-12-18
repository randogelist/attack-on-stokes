# Stage C₀ — CX_KGRH_POLYNOMIAL_STRONG_COFINAL

Classification: CX — explicit conjectural input.  
Role: sole conjectural input to the value-only conditional receiver.

## Statement

Let
[
Z_k=\zeta(2k+3),\qquad k\geq0.
]

For every finite (r\geq0), every nonconstant polynomial
[
F\in\mathbb Q[X_0,\ldots,X_r],
]
and every integer (J\geq2), there exists an integer (j\geq J) such that the function initially defined on (\Re s>1) by
[
\mathscr K_{F,j!}(s)
=
\exp\left(
\phi(j!)
\sum_{\substack{p\text{ prime}\\p\equiv1\pmod{j!}}}
e^{2\pi iF(Z_0,\ldots,Z_r)(p-1)}p^{-s}
\right)
]
admits a holomorphic, zero-free continuation to
[
\Re s>\frac12.
]

The corresponding logarithmic derivative is
[
D_{F,L}(s)=
\phi(L)\sum_{p\equiv1\pmod L}
(\log p)e^{2\pi iF(Z_0,\ldots,Z_r)(p-1)}p^{-s}.
]

## Quantifiers

The exact order is
[
\forall r\ \forall F\text{ nonconstant}\ \forall J\geq2\exists j\geq J:\ \operatorname{KGRH}(F,j!).
]

The chosen (j) may depend on (F) and (J). A single common sequence for all polynomials is not part of this CX.

## Consequence

Holomorphic zero-free continuation implies (D_{F,j!}) is holomorphic near (s=1), so
[
\lim_{\sigma\downarrow1}(\sigma-1)D_{F,j!}(\sigma)=0.
]

This gives `PAdm_K(F)`. If (F(Z_0,\ldots,Z_r)) were rational (a/q), any selected factorial with (q\mid j!) would make the phase identically one on the progression, and PNT-AP would give normalized limit one. Therefore every nonconstant polynomial value is irrational; in particular no nonzero polynomial can vanish. This proves algebraic independence.

## Strength and caveats

- The CX is stronger than the weak Abelian condition.
- The weak condition is enough for the forward algebraic-independence receiver.
- The strong condition is not known to follow from classical RH, the Apéry representation, positive Gram geometry, or HVR.
- The exponential definition gives a nonzero holomorphic function only in the initial half-plane. The conjecture concerns a zero-free holomorphic continuation across the larger half-plane; it is not automatic from the exponential notation.
- No uniformity in (F), (r), or the selected (j) beyond the displayed quantifiers is assumed.

## Status

CX — not proved. It must remain explicit in every conditional theorem using it.
