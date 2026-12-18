# P-ADMISSION node construction — exact obligations

**Endpoint:** `P_ADMISSION_NODE_CONSTRUCTION`  
**Status:** finite-dimensional construction theorem specified on paper; Lean constructor not yet implemented.

## 1. Input data

Fix a finite coordinate set (I\subset\mathbb N\times\mathbb N), a
polynomial (P\in\mathbb Q[X_i:i\in I]), and the arithmetic coordinate
vector
[
 Z_i=\zeta^{(m)}(2k+3),\qquad i=(k,m).
]
Assume
[
 P(Z)=0.
]
Let
[
 g_i=(\partial_iP)(Z).
]
For a tangent (h\in\mathbb C^I), the finite P-functional is
[
 \mathfrak P_P(h)=g^Th.
]

The polynomial must be supported on (I). The source predicate
`SupportedOn I P` is intended to encode this through vanishing formal
partial derivatives outside (I); a separate algebraic lemma should verify
that this predicate is equivalent to membership in the subalgebra generated
by the variables indexed by (I), in characteristic zero.

## 2. Finite GP Gram matrix

For a cutoff (M), define
[
 K^{(M)}_{ij}
 =\sum_{1\leq N\leq M}
 N^{-3}\phi_i(N)\phi_j(N),
 \qquad
 \phi_{(k,m)}(N)=N^{-2k}(-\log N)^m.
]
The matrix is real symmetric. By GP_STRICT_GRAM, for each fixed finite (I)
there exists (M_0(I)) such that
[
 M\geq M_0(I)\implies K_I^{(M)}\succ0.
]
The source-level bridge needed before using this fact in Lean is
[
 c^T K_I^{(M)}c
 =
 \sum_{1\leq N\leq M}N^{-3}
 \left(\sum_{i\in I}c_i\phi_i(N)\right)^2.
]
The current `GPFiniteGram.lean` proves nonnegativity of the right-hand
feature quadratic. It does not yet include the matrix-expansion theorem.
That expansion must be a separate, independently checked source step.

## 3. Riesz vector construction

Once the matrix expansion and strict positivity are available, (K_I^{(M)})
is invertible. Define
[
 r=(K_I^{(M)})^{-1}g.
]
Then
[
 K_I^{(M)}r=g
]
and, for every tangent (h),
[
 r^TK_I^{(M)}h
 =(K_I^{(M)}r)^Th
 =g^Th
 =\mathfrak P_P(h).
]
Thus the P-functional has a unique Gram representative.

This construction does not require the relation (P(Z)=0) for the Riesz
identity itself; the relation condition identifies which polynomial
gradients are relevant to arithmetic relation detection.

## 4. Correct role of the current Lean structure

The current `PAdmissionNode` includes:
- `relation`: the arithmetic relation condition;
- `support`: finite derivative support;
- `gramCutoff`: selected finite truncation;
- `gramPositiveDefinite`: explicit strict-positivity obligation;
- `rieszCoefficients`: a candidate representing vector;
- `gramRepresentation`: explicit equality witness.

The last two fields are obligations, not computed outputs. The projection
theorem `admittedPFunctional_eq_gramPairing` simply exposes the supplied
witness. It does not prove that the Riesz vector exists or calculate it from
the gradient.

This is deliberate until the finite matrix-expansion theorem and a
finite-dimensional matrix inverse interface are formalized. The structure
is a certified-data interface, not yet a constructor theorem.

## 5. Lean implementation sequence

1. Introduce a finite matrix (K_I^{(M)}) indexed by the subtype
   ({i // i\in I}).
2. Prove symmetry from `gramFinite_symm`.
3. Prove the matrix quadratic expansion from the feature quadratic.
4. Import/formalize the eventual strict-positivity result.
5. Derive `Matrix.PosDef` and `IsUnit K.det`.
6. Define (r=K^{-1}g) and prove (Kr=g).
7. Extend the finite vector (r) to the ambient index type by zero outside
   (I).
8. Prove the P-functional / Gram-pairing identity.
9. Replace the explicit witness field by a constructor theorem once all
   obligations are discharged.

## 6. Evidence boundary

The finite Riesz identity is a complete linear-algebra derivation once
(K_I^{(M)}\succ0) is supplied. The actual Lean constructor is not yet
present. No claim is made that every arithmetic relation currently yields a
constructed `PAdmissionNode`.
