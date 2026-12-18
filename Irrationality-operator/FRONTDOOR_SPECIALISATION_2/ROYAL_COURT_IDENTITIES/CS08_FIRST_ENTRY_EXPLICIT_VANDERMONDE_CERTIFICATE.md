# CS08_FIRST_ENTRY_EXPLICIT_VANDERMONDE_CERTIFICATE

**Target:** CS08 tail-rank / first enhanced coordinates.
**Status:** exact unconditional finite determinant identity.
**Scope:** trivial primitive character, k=1, m=0, deformation derivative orders q=0,1,2.
**Role:** concrete finite witness; does not replace the general prime-row proof.

## 1. First three coefficient rows

For the trivial primitive character, L(s,χ₀)=ζ(s). With k=1 and m=0,
  C_q(j)=(j+1)_(q) ζ(5+2j).

Thus:
  C_0(j)=ζ(5+2j),
  C_1(j)=(j+1)ζ(5+2j),
  C_2(j)=j(j+1)ζ(5+2j).

## 2. Three consecutive columns

For any j≥L, take columns j,j+1,j+2. The matrix is
  M_j =
  [ ζ(5+2j)       ζ(7+2j)       ζ(9+2j)
    (j+1)ζ(5+2j)  (j+2)ζ(7+2j)  (j+3)ζ(9+2j)
    j(j+1)ζ(5+2j) (j+1)(j+2)ζ(7+2j)
                                  (j+2)(j+3)ζ(9+2j) ].

Factor the zeta value from each column. The remaining matrix is
  V_j =
  [ 1       1       1
    x₁      x₂      x₃
    x₁(x₁-1) x₂(x₂-1) x₃(x₃-1) ],
where x₁=j+1, x₂=j+2, x₃=j+3.

The row polynomials 1, X, X(X-1) are monic of degrees 0,1,2.
Their evaluation determinant is the Vandermonde determinant:
  det(V_j)=(x₂-x₁)(x₃-x₁)(x₃-x₂)=1·2·1=2.

Therefore
  det(M_j)=2 ζ(5+2j)ζ(7+2j)ζ(9+2j)>0.

Positivity follows from the Euler/Dirichlet series for ζ(s) at real s>1.

This gives an explicit invertible digit block in every tail for this
three-coordinate subfamily, with no RH or prime-row independence input.

## 3. General q-only block

For q=0,...,d-1, the coefficient rows are
  C_q(j)=(j+1)_(q) ζ(5+2j).

Choose consecutive columns j,...,j+d-1. After factoring their positive
zeta values, the remaining determinant is the Vandermonde determinant
at x_r=j+r+1, because the falling factorial polynomials
  (X)_(q), q=0,...,d-1
are monic of successive degrees.

Hence
  det = (∏_(r=0)^(d-1) ζ(5+2(j+r)))
        (∏_(0≤a<b<d)(b-a)) > 0.

The second factor is the positive integer
  ∏_(b=1)^(d-1) b!.

Thus every finite initial q-block for the trivial character, k=1,
m=0 has an explicit consecutive-column basis in every tail.

## 4. Explicit normalized digit Gram

The actual digit sensitivity at position r is divided by
  d_r=denom(b,j+r+1).

Thus the normalized coefficient matrix is
  N_j=M_j diag(d_0^(-1),d_1^(-1),d_2^(-1)).

Its determinant is
  det(N_j)=
    2 ζ(5+2j)ζ(7+2j)ζ(9+2j)/(d_0d_1d_2).

The row Gram matrix G_j=N_j N_j* is positive definite, and
  det(G_j)=|det(N_j)|²
   =4 [ζ(5+2j)ζ(7+2j)ζ(9+2j)]²/(d_0d_1d_2)² >0.

This is an exact finite GP/HVR-style Gram certificate for the first
three deformation-derivative coordinates. It proves that their three
digit-response directions are linearly independent in every tail.
It is a finite coefficient Gram, not an identification with the
separate Mangoldt-weighted FDSP2 Gram.

## 5. What this does and does not establish

Established:
- exact coefficient rows for the trivial character;
- explicit determinant for q=0,1,2;
- general Vandermonde determinant for q=0,...,d-1;
- arbitrarily late invertible digit blocks for this q-only subfamily.

Not established by this calculation:
- independence when multiple k, m or primitive characters vary;
- the full CS08 tail-rank theorem;
- the full multiblock nowhere-density provider;
- Lean verification.

The remaining general labels still use the ordinary prime-row donor after
falling-factorial separation. This explicit subfamily is a useful
sanity-check and a concrete test case for the Lean determinant adapter.
