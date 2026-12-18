# CS08_POLE_SEPARATION_TAIL_RANK

**Target:** CS08 full enhanced coefficient tail rank.
**Correction:** replaces the generic exponential-polynomial Dirichlet uniqueness plus separate falling-factorial extraction.
**Status:** complete on-paper proof architecture, conditional only on the existing FDSP2 ordinary prime-row independence theorem; Lean formalization pending.
**Signal:** !! substantial simplification.

## 1. Generating functions for the coefficient rows

For each label i=(χ,k,m,q), define
  C_i(j)=(j+1)_(q) L^(m)(2k+2j+3,χ),
and the ordinary generating function
  H_(χ,k,m)(z)
   =Σ_(j≥0)L^(m)(2k+2j+3,χ)z^j.

For |z|<1, absolute convergence permits exchanging sums:
  H_(χ,k,m)(z)
   =Σ_(n≥1) χ(n)(-log n)^m n^(-(2k+3))
        /(1-z/n²).

Let θ=z d/dz and define
  P_q(X)=∏_(r=0)^(q-1)(X+1-r),
with P_0=1. Since θ(z^j)=jz^j,
  Σ_(j≥0) C_i(j)z^j
   =P_q(θ)H_(χ,k,m)(z).

Thus all enhanced coefficient rows are generated from the ordinary
Dirichlet resolvent H by the fixed differential operators P_q(θ).

## 2. Meromorphic continuation and pole orders

The series
  H_(χ,k,m)(z)
   =Σ_n χ(n)(-log n)^m n^(-(2k+3))/(1-z/n²)
converges normally on compact subsets avoiding the discrete set
  {n² : n≥1},
because for n²>2 sup|z| on a fixed compact, the denominator is
uniformly bounded away from zero and
  Σ_n (log n)^m n^(-(2k+3))<∞.

Therefore H is meromorphic on ℂ with at most simple poles at z=n².
For a fixed n, the pole contribution is the single n-th summand:
  a_n/(1-z/n²),
where
  a_n=χ(n)(-log n)^m n^(-(2k+3)).

Use local coordinate u=1-z/n². Then
  θ=-(1-u)d/du.
A direct induction gives
  θ^q(u^(-1))
   =q!u^(-(q+1)) + terms of pole order at most q.
Since P_q is monic of degree q,
  P_q(θ)(u^(-1))
   =q!u^(-(q+1)) + lower pole orders.

Hence the enhanced generating function
  G_(χ,k,m,q)(z)=P_q(θ)H_(χ,k,m)(z)
has pole order exactly q+1 at z=n² whenever a_n≠0, and its
leading principal-part coefficient is q!a_n.

## 3. Tail relation becomes a polynomial, hence has no poles

Fix a finite set I of distinct enhanced labels and suppose
  Σ_(i∈I) α_i C_i(j)=0 for every j≥L.

Define
  F(z)=Σ_(j≥0)(Σ_i α_i C_i(j))z^j.
Because all coefficients from j=L onward vanish, F is a polynomial
of degree <L.

On |z|<1,
  F(z)=Σ_(i∈I) α_i G_i(z).

The right side has a meromorphic continuation to ℂ away from the
discrete pole set. By the identity theorem it equals the polynomial
F on the connected complement of that set. Therefore every principal
part at every z=n² must vanish.

This is the key replacement for the least-index exponential argument:
tail vanishing is converted directly into absence of poles.

## 4. Descend through the deformation derivative order q

Let Q be the largest q appearing in I. At z=n², only rows with
q_i=Q can contribute to the pole of order Q+1. Its coefficient is
  Q! Σ_(i:q_i=Q)
       α_i χ_i(n)(-log n)^(m_i)n^(-(2k_i+3)).
It must vanish for every n≥1.

In particular it vanishes for every prime p:
  Σ_(i:q_i=Q)
       α_i χ_i(p)(-log p)^(m_i)p^(-(2k_i+3))=0.

These are precisely the ordinary FDSP2 prime-row coefficients under
the injective map
  (χ,k,m) ↦ Ordinary(χ, h=2k+3, m).

The existing ordinary-row restriction of
  prime_rows_independent
therefore forces α_i=0 for every row with q_i=Q.

Remove those rows and repeat with the next-largest q. Finite descent
proves α_i=0 for every i∈I.

Thus for every finite I and every tail L, the coefficient sequences
  j ↦ C_i(j)
are linearly independent on j≥L. Equivalently, every tail of the
coefficient columns spans ℂ^|I|, giving arbitrarily late invertible
finite digit blocks.

## 5. Why this is simpler than the previous proof

The previous proof used:
1. a Dirichlet expansion with polynomial-in-j coefficients;
2. a least-index exponential-decay uniqueness lemma;
3. a separate falling-factorial polynomial coefficient extraction;
4. the ordinary prime-row theorem.

The pole-separation proof uses:
1. one meromorphic generating function;
2. pole order to isolate the largest q;
3. the ordinary prime-row theorem;
4. finite descent in q.

It eliminates the generic exponential-polynomial uniqueness lemma
entirely from the CS08 dependency chain.

It also gives a useful interpretation: q is exactly the pole-order
filtration of the HVR/Dirichlet resolvent, while the ordinary FDSP2
rows are the leading residues at each filtration level.

## 6. Scope and evidence boundary

This proof covers the full finite enhanced index family, including
varying primitive characters, k and m, because after isolating q the
remaining relation is exactly the ordinary prime-row relation.

It is valid on every coefficient tail j≥L.

Analytical assumptions used:
- absolute convergence for Re(s)≥5;
- normal convergence of the meromorphic resolvent series off its
  discrete pole set;
- the existing FDSP2 ordinary prime-row independence theorem.

No RH, QQRH, PNT, or zero-location assumption is used.

The source-level prime-row donor remains subject to exact native
receipt/source-closure reconciliation. The pole-separation proof
itself has not been Lean-formalized or worker-verified.

No P-admission, OZDI, or differential-algebraic independence over
ℂ(s) is asserted.
