# CS08_BINARY_UNISOLVENCE_ALL_SIGMA

**Parent:** CS08_FDSP2_DERIVATIVE_ENHANCED_FIBERS
**Correction:** replaces the positive-σ alphabet-growth restriction.
**Status:** complete on-paper finite-dimensional argument; Lean formalization pending.
**Scope:** every 0≤σ≤1, using only the two admissible digits 1 and 2.

## 1. Uniform digit fact

The FRONTDOOR arithmetic certificate gives
  alphabet(b,σ,ℓ)≥2
for every b≥2, 0≤σ≤1 and ℓ≥0.

Thus every digit position admits the two choices
  c_ℓ=1 or c_ℓ=2,
regardless of σ. No alphabet-growth assumption is needed.

## 2. Tail-spanning coefficient columns

Fix a finite enhanced label block I of cardinality d. Its affine
readout has the form
  V(c)=B+Σ_(ℓ≥0) a_ℓ C(ℓ),
where
  a_ℓ=c_ℓ/denom(b,ℓ+1),
  C(ℓ)=(C_i(ℓ))_(i∈I)∈ℂ^d.

The CS08 coefficient-row theorem proves that the scalar sequences
  ℓ↦C_i(ℓ), i∈I,
are linearly independent on every tail ℓ≥L. Equivalently, for every
L the vector columns {C(ℓ):ℓ≥L} span ℂ^d.

Multiplying each column by the nonzero scalar
1/denom(b,ℓ+1) preserves this property.

Consequently, beyond any finite prefix and beyond any previously
selected indices, we can choose d fresh positions whose normalized
coefficient columns form a basis of ℂ^d.

## 3. Binary subset-sum unisolvence

Let V=ℂ^d. Start with S₀={0}. Recursively, at stage r choose a
basis v_(r,1),...,v_(r,d) from fresh normalized coefficient columns
and put
  S_(r+1)=S_r ∪ ⋃_(j=1)^d (S_r+v_(r,j)).

Every point in S_r is realized by a binary choice at the selected
digit positions: choose digit 1 for an unused vector and digit 2
for the one vector selected at that stage. Thus S_r is contained in
the finite set of readout increments attainable by admissible digits.

**Lemma.** S_r is unisolvent for complex polynomials on ℂ^d of total
degree at most r.

Proof by induction.
For r=0, a constant polynomial vanishing at 0 is zero.
Suppose S_r is unisolvent through degree r and P has degree at most
r+1 and vanishes on S_(r+1). For each basis vector v_(r,j),
  Δ_(v_(r,j))P(x)=P(x+v_(r,j))-P(x)
vanishes on S_r. Its degree is at most r, so by induction it is
identically zero.

Thus P is invariant under translation by each vector in a basis.
After an invertible linear change of coordinates, P is periodic with
period 1 in every coordinate. A polynomial over ℂ with period 1
in one variable is independent of that variable (compare its
highest-degree term under translation). Hence P is constant.
Since P(0)=0, P=0.

This proves the lemma.

## 4. Polynomial nonvanishing in every code cylinder

Fix a nonzero polynomial P in d enhanced readout coordinates, of
total degree D, and any nonempty cylinder in the admissible code space.

Freeze all digits outside a finite set of selected positions, including
the arbitrary prefix defining the cylinder. The selected positions
are chosen in D successive blocks, each block consisting of d fresh
positions whose normalized coefficient columns form a basis.

Vary each selected digit only between 1 and 2. Relative to the
all-ones choice, the resulting readout increments contain S_D.
If P vanished for every admissible binary choice, then the translated
polynomial
  Q(y)=P(V_base+y)
would vanish on S_D. Since deg Q≤D, unisolvence forces Q=0,
contradicting P≠0.

Therefore every nonempty cylinder contains a code c with P(V(c))≠0.
The polynomial-relation zero set has empty interior.

The uniform coefficient majorant from CS08_POSITIVE_SIGMA_CONTINUITY
makes each V_i continuous. Hence every such zero set is closed and
nowhere dense.

This proves the single-block polynomial nowhere-density statement
for every 0≤σ≤1, including σ=0.

## 5. Multiblock extension

For a finite tuple of parameter blocks, apply the same construction
separately in each block. In each stage, take the union of the
individual block bases. This is a basis of the direct-sum output space
because the blocks occupy separate coordinate factors.

The same binary subset-sum unisolvence proof establishes nowhere
density for every nonzero polynomial relation involving finitely many
coordinates across finitely many parameter blocks.

Enumerating the countably many such relations gives a meagre family
of bad relations. Mycielski's theorem, applied to the perfect Polish
code space and the corresponding finite-arity meagre relations,
produces a perfect set P avoiding every relation on tuples of
pairwise distinct parameters.

Thus the CS04 perfect-set fusion route is available for the full
parameter interval, conditional on formalizing the CS08 coefficient
lemma and the topological adapter.

## 6. Consequence and limits

The derivative-enhanced Royal Court extension is now A-Tierable-potential
for every 0≤σ≤1 at the on-paper level, subject to the explicit
coefficient-row theorem and multiblock fusion formalization.

The former σ=0 WX obstruction is closed on paper by binary
unisolvence. No growing alphabet is needed.

Still not established:
- Lean formalization/native verification of CS08;
- completion/final certification of the existing CS02–CS07 root;
- differential-algebraic independence over ℂ(s);
- any FDSP₂ positive-t germ to numerical differential-independence
  transfer beyond the explicitly selected special values;
- P-admission or OZDI.

No Lean compilation, worker submission, or kernel verification is claimed.
