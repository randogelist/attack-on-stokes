# Shared-parameter FDSP rank obstruction

**Endpoint:** FDSP_SHARED_PARAMETER_RANK_OBSTRUCTION  
**Status:** exact finite-dimensional linear-algebra obstruction; complete on paper.

## 1. Native one-parameter family

The inspected FDSP2 transform is parameterized by one shared scalar \(t\):
\[
F(s,t)=\sum_{n\ge1}A_c(t/n^2)n^{-s}.
\]
For a finite arithmetic coordinate set \(I\), define the simultaneous
coordinate map
\[
\Psi_I(t)=\bigl(G_{k,m}(t)\bigr)_{(k,m)\in I}\in\mathbb C^I.
\]
Its derivative at zero is the single vector
\[
D\Psi_I(0)(1)=
\bigl(G'_{k,m}(0)\bigr)_{(k,m)\in I}.
\]
Therefore
\[
\operatorname{rank}D\Psi_I(0)\le1.
\]
For \(|I|>1\), this shared-parameter map cannot be surjective onto
\(\mathbb C^I\).

The nonzero coordinate derivatives
\[
G'_{k,m}(0)
=(k+1)\frac{a_{k+1}}{a_k}\zeta^{(m)}(2k+5)\ne0
\]
show that the shared tangent has nonzero components in every coordinate.
They do not increase its rank beyond one.

## 2. Why the product Jacobian is a different object

The previously constructed map
\[
\Phi_I((t_i)_{i\in I})_i=G_i(t_i)
\]
has diagonal invertible Jacobian. But it uses \(|I|\) independent scalar
parameters. It is a product of coordinatewise copies of the FDSP analytic
germ, not the original single-parameter FDSP family as presently declared.

To use it as an FDSP deformation, one must prove a product-closure or
multi-parameter extension theorem for the FDSP construction and show that
the relevant algebraic-independence theorem applies to that product family.
No such theorem is presently identified.

## 3. Consequence for P-functional detection

For a nonzero relation gradient \(g\in\mathbb C^I\), the native shared-t
tangent detects the P-functional exactly when
\[
g^T D\Psi_I(0)(1)\ne0.
\]
This is one scalar nonvanishing condition. The minimal-relation theorem
\(g\ne0\) does not imply it: a nonzero vector can be orthogonal to the
shared tangent vector.

Thus the exact native one-parameter separation endpoint is:
\[
\boxed{g^T(G_i'(0))_{i\in I}\ne0.}
\]
It must be proved for the gradients arising from the actual arithmetic
relation ideal, or one must construct a genuinely admissible larger
parameter family.

## 4. Corrected endpoint status

- The diagonal product-map determinant remains a valid abstract analytic
  calculation.
- The native shared-t FDSP map has rank at most one.
- Full finite-dimensional native FDSP tangent separation remains open.
- No numerical algebraic independence conclusion follows from either
  derivative calculation alone.
