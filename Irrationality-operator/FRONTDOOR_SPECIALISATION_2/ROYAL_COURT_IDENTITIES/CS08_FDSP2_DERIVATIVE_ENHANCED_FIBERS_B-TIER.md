# CS08_FDSP2_DERIVATIVE_ENHANCED_FIBERS

**Parent:** ROYAL_COURT_IDENTITIES / CS04_PERFECT_ALGEBRAIC_INDEPENDENCE
**Donor:** FDSP2_HYPERTRANSCENDENCE/Spine/Family.lean, theorem prime_rows_independent
**Status:** coefficient-row independence and positive-σ polynomial nowhere-density derived on paper; Lean adapter pending.
**Scope:** fixed b≥2 and 0≤σ≤1. The σ=0 extension is supplied by CS08_BINARY_UNISOLVENCE_ALL_SIGMA.md.

## 1. Enhanced readouts

For an admissible code c, define
  A_c(z)=1+Σ_(ℓ≥0) a_ℓ z^(ℓ+1),
  a_ℓ=c_ℓ/denom(b,ℓ+1).

For a primitive character χ and k≥1, define
  V_(χ,k,m,q)(c)
   = [∂_s^m ∂_t^q
       Σ_(n≥1) χ(n)A_c(t/n²)n^(-s-2k-1)]_(s=0,t=1).

Termwise differentiation in the absolutely convergent region gives
  V_i(c)=B_i+Σ_(ℓ≥0)a_ℓ C_i(ℓ),
where for i=(χ,k,m,q)
  B_i = if q=0 then L^(m)(2k+1,χ) else 0,
and
  C_i(ℓ)=(ℓ+1)_(q) L^(m)(2k+2ℓ+3,χ).

Here (ℓ+1)_(q) is the falling factorial. It vanishes when ℓ+1<q.
For q=0 it equals 1.

The coefficient identity follows from
  A_c^(q)(n^(-2))/n^(2q)
    =Σ_(ℓ≥0)(ℓ+1)_(q)a_ℓ n^(-2ℓ-2),
with the zero terms automatically removed by the falling factorial.

## 2. Finite coefficient-row independence

Let I be a finite set of distinct labels i=(χ_i,k_i,m_i,q_i).
Suppose
  Σ_(i∈I) α_i C_i(ℓ)=0
for every ℓ≥L, where L is arbitrary.

Expanding the differentiated Dirichlet series yields
  Σ_(n≥1)n^(-2ℓ)P_n(ℓ)=0,
where
  P_n(X)=Σ_(q) (X+1)_(q)
      Σ_(i∈I,q_i=q}
       α_i χ_i(n)(-log n)^(m_i)n^(-2k_i-3).

Each P_n is a polynomial of degree at most q_max.

Assume some P_n is nonzero and choose the least such n₀. Multiply
the identity by n₀^(2ℓ):
  P_(n₀)(ℓ)
   =-Σ_(n>n₀)(n₀/n)^(2ℓ)P_n(ℓ).

For a fixed integer L₀≥0, the coefficient bound
  |P_n(ℓ)| ≤ C(ℓ+1)^(q_max)
                  Σ_(i∈I) n^(-2k_i-3)(1+log(n))^(m_i)
holds with C depending only on the finite relation. The series on the
right is summable in n because k_i≥1. For ℓ≥L₀, factor
  (n₀/n)^(2ℓ)
   ≤ (n₀/(n₀+1))^(2(ℓ-L₀))(n₀/n)^(2L₀).
Thus the right side is bounded by a constant times
  (ℓ+1)^(q_max)(n₀/(n₀+1))^(2(ℓ-L₀)),
which tends to zero. Hence P_(n₀)(ℓ)→0. A nonzero polynomial cannot
tend to zero along the positive integers. Contradiction.

Therefore P_n=0 for every n.

For each fixed n, the falling factorial polynomials
  (X+1)_(q), q=0,...,q_max,
are linearly independent (distinct degrees and leading coefficient 1).
Thus for each q and every n,
  Σ_(i∈I,q_i=q)
    α_i χ_i(n)(-log n)^(m_i)n^(-2k_i-3)=0.

The corresponding ordinary FDSP₂ prime rows have labels
  Ordinary(χ_i, h_i=2k_i+3, m_i).
They are distinct for distinct triples (χ_i,k_i,m_i). The existing
source theorem prime_rows_independent in
FDSP2_HYPERTRANSCENDENCE/Spine/Family.lean therefore forces every
α_i=0 within each q-block.

Hence the finite coefficient sequences are linearly independent:
  {ℓ↦C_i(ℓ):i∈I} is linearly independent over ℂ.

Because the argument began with an arbitrary tail ℓ≥L, every tail
of the coefficient-column family spans ℂ^|I|. In particular, for
every L there exist distinct ℓ₁,...,ℓ_d≥L such that
  det(C_i(ℓ_j))_(i,j) ≠ 0.

## 3. Positive-σ digit-grid nonvanishing

Fix 0<σ≤1. The existing FRONTDOOR definitions give
  alphabet(b,σ,ℓ)=ratio(b,ℓ)/weight(b,σ,ℓ).

The exponent
  e(σ)=2(1-σ)/(1+2σ)
satisfies e(σ)<2. Since ratio(b,ℓ) has quadratic order in
denom(b,ℓ), while the uncapped weight has order at most
denom(b,ℓ)^e(σ) (and is polynomially bounded when σ=1), the
existing denominator-growth estimates imply
  alphabet(b,σ,ℓ)→∞.

Let P∈ℂ[X₁,...,X_d] be nonzero of total degree D, and fix any
nonempty cylinder in the admissible code space, fixing an initial
finite digit prefix.

By §2 choose d distinct indices ℓ_j beyond that prefix such that
the matrix C_i(ℓ_j) is invertible. Choose them sufficiently far out
that each alphabet(b,σ,ℓ_j)>D.

Fix all digits except these d selected digits. As the selected digits
vary independently over
  {1,2,...,alphabet(b,σ,ℓ_j)},
the finite readout vector (V_i(c))_(i∈I) is an affine map with
invertible linear part
  (C_i(ℓ_j)/denom(b,ℓ_j+1))_(i,j).

Therefore P composed with this affine map is a nonzero polynomial
in d variables of total degree at most D. A nonzero polynomial of
degree at most D in each variable cannot vanish on a Cartesian
product having more than D distinct values in every coordinate.
Consequently at least one admissible choice of the selected digits
satisfies P(V(c))≠0.

Since this works inside every code cylinder, the zero set
  {c:P(V(c))=0}
has empty interior in the code space. Continuity of the readouts
makes the zero set closed; hence it is nowhere dense.

## 4. Multiblock version and Royal Court fusion

For finitely many distinct parameters x₁,...,x_s, use their unique
admissible codes. A nonzero polynomial in finitely many enhanced
coordinates across these parameters can be treated by selecting, in
each parameter block, enough late digit coordinates to make its
finite coefficient map invertible. The combined map is block diagonal.
The same Cartesian-grid argument proves empty interior on every
product cylinder.

Thus the CS03-style multiblock polynomial zero sets are nowhere dense
for the enhanced readout family, provided 0<σ≤1 and the source
continuity adapters are supplied.

The existing CS04 countable-relation Cantor fusion can then be reused
with this new nowhere-dense provider to produce a compact perfect
P⊂S on which the entire countable enhanced family is jointly
algebraically independent over the countable field K.

This is a new conditional source-level route, not a result of the
currently frozen Royal Court root.

## 5. Scope and obstruction at σ=0

At σ=0, the exponent e(0)=2 and the cap can force
  alphabet(b,0,ℓ)=2.
The digit-grid argument requiring more than D values in each
selected coordinate then fails for degree D≥2.

The original CS01/KX04 polynomial-fiber theorem still handles the
original order-zero Royal Court coordinates at σ=0. It does not
automatically handle the enhanced derivative coordinates.

Therefore this CS08 derivation currently covers 0<σ≤1 only. A
separate binary-code polynomial nonvanishing argument is required
for σ=0.

## 6. Evidence classification

BX-01: Exact enhanced-coordinate affine coefficient formula.
  Derived from FDSP₂ mixed derivatives and absolute convergence.

BX-02: Finite coefficient-row independence on every tail.
  Derived by exponential separation in ℓ, falling-factorial basis
  separation in q, and the existing FDSP₂ ordinary prime-row
  independence theorem.

BX-03: Positive-σ finite-grid polynomial nonvanishing.
  Derived using tail-spanning coefficient columns and alphabet growth.

BX-04: Positive-σ multiblock nowhere-density adapter.
  Derived on paper; CS03/CS04 Lean adapters remain to be prepared.

WX-01: Native Lean formalization and verification of CS08.
WX-02: Current Royal Court CS02–CS07 native completion/final certification.
WX-03: Any transfer from the resulting special-value family to
       differential algebraic independence over ℂ(s).

No RH premise is needed for this finite coefficient argument.
No P-admission or OZDI consequence is asserted.
No Lean compilation, worker submission, or kernel verification is claimed.
