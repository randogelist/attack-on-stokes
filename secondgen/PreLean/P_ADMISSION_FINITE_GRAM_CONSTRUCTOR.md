# Constructive finite P-ADMISSION theorem

**Endpoint:** P_ADMISSION_FINITE_GRAM_CONSTRUCTOR  
**Status:** complete finite-dimensional construction on paper, conditional only on a cutoff strict-Gram certificate; Lean implementation pending.  
**Purpose:** replace the current arbitrary Riesz/positivity fields by a constructor from finite relation data and an explicit Gram cutoff certificate.

## 1. Finite arithmetic relation

Let I be a finite subset of N x N and
P in Q[X_i : i in I], with Z_i = zeta^(m)(2k+3) for i=(k,m).
Assume P(Z)=0. Let g_i=(partial_i P)(Z), and define
P_P(h)=sum_i g_i h_i.
The minimal-relation argument gives g != 0 whenever P is chosen nonzero
of least total degree in a nonzero relation ideal.

## 2. Finite Gram matrix and its feature expansion

For M in N, define
K^(M)_ij = sum_{n<M} w_n phi_i(n) phi_j(n),
where w_n=(n+1)^(-3) and
phi_(k,m)(n)=(n+1)^(-2k)(-log(n+1))^m.

For real coefficient vectors a,b on I, define
Q_M(a,b)=sum_{i,j in I} a_i b_j K^(M)_ij.
Finite distributivity and interchange of finite sums give
Q_M(a,b)=sum_{n<M} w_n
  (sum_i a_i phi_i(n))(sum_j b_j phi_j(n)).
In particular,
Q_M(a,a)=sum_{n<M}w_n(sum_i a_i phi_i(n))^2
        = gramQuadratic(M,I,a).

This is the exact finite Gram expansion. It is an algebraic identity; no
limit or convergence theorem is involved.

The matrix is symmetric. If M is beyond the eventual full-rank cutoff
M0(I) from GP_STRICT_GRAM, then K_I^(M) is positive definite and invertible.

## 3. Riesz vector is constructed, not postulated

Define r=(K_I^(M))^(-1)g. Then K_I^(M)r=g. For any complex tangent h,
extend the real matrix bilinearly. Symmetry gives
  gramPairing_M(r,h)
    = r^T K_I^(M) h
    = (K_I^(M)r)^T h
    = g^T h
    = P_P(h).

The Riesz vector is unique by invertibility. If g != 0, then r != 0.

## 4. Constructive admission data

A finite P-admission certificate consists of:
- finite coordinate set I;
- polynomial P supported on I;
- proof P(Z)=0;
- cutoff M beyond M0(I);
- proof K_I^(M) is positive definite;
- tangent h on I.

From these data, r is uniquely determined and the representation theorem
follows. The Riesz vector and representation equality should be theorem
outputs, not independent input fields.

The current PAdmissionNode stores gramPositiveDefinite, rieszCoefficients,
and gramRepresentation as fields. The constructive refactor should replace
those three fields by a cutoff certificate and derive the latter two from
finite matrix inversion.

## 5. Lean implementation plan

Create a finite subtype I' = {i : N x N // i in I} and define a matrix
K : Matrix I' I' R. Recommended proof order:

1. gramMatrixEntry: define each entry by the finite sum over n<M.
2. gramMatrix_symm: derive symmetry from gramFinite_symm.
3. gramQuadratic_eq_matrix: prove the finite sum interchange above.
4. gramMatrix_posDef_of_cutoff: consume the eventual-rank certificate for
   M >= M0(I).
5. gramMatrix_isUnit_det: obtain invertibility from positive definiteness.
6. rieszVector: define r=K^{-1}g using Matrix.inv.
7. gramMatrix_mul_riesz: prove Kr=g.
8. pFunctional_eq_gramPairing: rewrite by the matrix equation and symmetry.
9. pAdmissionNode_of_relation: construct the node and return the Riesz
   vector and representation theorem.

Keep the real positive-definite matrix and its complex-bilinear extension
distinct. Do not claim a Hermitian norm identity for the complex-linear
P-functional g^T h.

## 6. Crucial boundary: tangent detection is not relation persistence

The FDSP boundary product Jacobian proves that a nonzero minimal-relation
gradient has a tangent direction with nonzero first derivative. This is
consistent with P(Z)=0: it says the deformation leaves the relation
hypersurface transversely.

It does not show that P(Phi(t))=0 for t != 0, and therefore does not
contradict P(Z)=0. To deduce that the relation ideal is zero, one still
needs an independent reason that every numerical relation lifts to a
relation of the FDSP function/germ family, or an arithmetic identity
forcing persistence along the deformation. Neither follows from the
Jacobian alone.

Thus this constructor closes the finite P-ADMISSION data layer; it does not
close WX-01 or GLOBAL_P_CLOSURE.

## 7. Evidence boundary

The finite Gram expansion and Riesz construction are complete on paper
conditional on the strict finite-cutoff certificate. No Lean compilation,
kernel check, or worker verification has been performed.
