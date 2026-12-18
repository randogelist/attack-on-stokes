# Nonvanishing gradient of a minimal arithmetic polynomial relation

**Endpoint:** `P_MINIMAL_RELATION_GRADIENT`  
**Status:** complete on-paper algebraic lemma; Lean formalization pending.  
**Signal:** ! — gives a nonzero first-order P-covector for every minimal nonzero relation.

## 1. Setup

Let (I) be finite, (K) a characteristic-zero field, (L/K) a field
extension, and (z=(z_i)_{i\in I}\in L^I). Let
[
 \operatorname{ev}_z:K[X_i:i\in I]\to L
]
be evaluation and (J=\ker(\operatorname{ev}_z)).

Assume (J\ne(0)). Choose a nonzero (P\in J) of minimal total degree.

## 2. The gradient cannot vanish identically at z

Suppose, for contradiction, that
[
 \left(\frac{\partial P}{\partial X_i}\right)(z)=0
 \qquad\text{for every }i\in I.
]
Since evaluation is a ring homomorphism, every formal partial derivative
[
 P_i=\frac{\partial P}{\partial X_i}
]
also belongs to (J).

Because (K) has characteristic zero, a nonconstant polynomial has at
least one nonzero formal partial derivative. The polynomial (P) cannot be
constant: a nonzero constant cannot evaluate to zero, while (P\ne0).
Hence there is some (i\in I) with (P_i\ne0).

But
[
 \deg(P_i)<\deg(P).
]
Thus (P_i) is a nonzero element of (J) of strictly smaller total degree,
contradicting minimality.

Therefore
[
 \boxed{
 \nabla P(z)
 =
 \left(
 (\partial_iP)(z)
 \right)_{i\in I}
 \ne0.
 }
]

## 3. Consequence for P-ADMISSION

For any tangent (h\in L^I), define
[
 \mathfrak P_P(h)=\nabla P(z)^T h.
]
The covector (
abla P(z)) is nonzero, so there exists at least one
coordinate tangent (e_i) for which
[
 \mathfrak P_P(e_i)=(\partial_iP)(z)\ne0.
]
Thus the P-functional is a nonzero linear functional on the full finite
tangent space (L^I).

If (K_I^{(M)}) is any invertible finite GP Gram matrix, its bilinear
Riesz representative
[
 r=(K_I^{(M)})^{-1}\nabla P(z)
]
is also nonzero and uniquely represents the P-functional.

## 4. Important limitation

This does not show that the particular FDSP tangent subspace (T\subseteq
L^I) contains a direction detected by (mathfrak P_P). A nonzero
covector can vanish on a proper subspace.

The remaining tangent-separation condition is precisely
[
 T\not\subseteq\ker(\mathfrak P_P),
]
or, for a parameterized deformation (F), that
[
 \nabla P(z)^T DF(c_0)\ne0
]
for at least one admissible parameter direction.

This is still a rank/transversality problem for FDSP and KING/Royal Court;
the minimal-degree lemma does not solve it.

## 5. Formalization plan

- Define total degree for `MvPolynomial I K`.
- Use characteristic-zero derivative nontriviality for a nonconstant
  multivariate polynomial.
- Show evaluation of each formal partial derivative is zero under the
  contradiction hypothesis.
- Apply minimality of total degree.
- Derive a nonzero coordinate of the evaluated gradient.
- Reuse the finite Gram invertibility theorem to show its Riesz vector is
  nonzero.

No Lean compilation or kernel verification is claimed.
