# CS08_POSITIVE_SIGMA_CONTINUITY_AND_FUSION_ADAPTER

**Parent:** CS08_FDSP2_DERIVATIVE_ENHANCED_FIBERS
**Status:** on-paper completion of the positive-σ topological adapter; Lean source pending.
**Scope:** fixed b≥2, 0<σ≤1.

## 1. Uniform coefficient bound

For every admissible code,
  0≤a_ℓ=c_ℓ/denom(b,ℓ+1)≤1/denom(b,ℓ).

The FRONTDOOR denominator grows super-exponentially:
  denom(b,ℓ)≥b^(3^(ℓ+1))≥2^(3^(ℓ+1)).

For a fixed enhanced label i=(χ,k,m,q), the coefficient is
  C_i(ℓ)=(ℓ+1)_(q)L^(m)(2k+2ℓ+3,χ).

Since |χ(n)|≤1 and 2k+2ℓ+3≥5,
  |L^(m)(2k+2ℓ+3,χ)|
   ≤Σ_(n≥1)(log n)^m n^(-2k-2ℓ-3)
   ≤Σ_(n≥1)(log n)^m n^(-5)
   =:C_(k,m)<∞.

Also |(ℓ+1)_(q)|≤(ℓ+1)^q. Hence
  |a_ℓ C_i(ℓ)|
   ≤ C_(k,m)(ℓ+1)^q / denom(b,ℓ).

The majorant is summable. Therefore the enhanced readout series
  V_i(c)=B_i+Σ_ℓ a_ℓ(c)C_i(ℓ)
converges uniformly over all admissible codes.

Each finite partial sum depends on finitely many discrete code coordinates
and is continuous in the product topology. Uniform convergence implies
V_i is continuous on the compact admissible code space.

Through the existing code-to-readout homeomorphism, the corresponding
function on H(b,σ) is continuous.

## 2. Positive-σ alphabet growth

Recall
  ratio(b,ℓ)=A_ℓ(A_ℓ-1)+1,
  A_ℓ=denom(b,ℓ),
and
  weight(b,σ,ℓ)
   =min(ratio(b,ℓ)/2,
        max((ℓ+3)^2,ceil(A_ℓ^e))),
  e=2(1-σ)/(1+2σ).

For σ>0, e<2. Thus for sufficiently large ℓ,
  weight(b,σ,ℓ)≤max((ℓ+3)^2,2A_ℓ^e)
and
  alphabet(b,σ,ℓ)=ratio/weight
  ≥ c A_ℓ^(2-e) / max(1,(ℓ+3)^2/A_ℓ^e)
for a fixed c>0 and all sufficiently large ℓ.
Since A_ℓ grows super-exponentially and 2-e>0,
  alphabet(b,σ,ℓ)→∞.

At σ=1, e=0 and the same conclusion follows from
  weight≤max((ℓ+3)^2,1)=(ℓ+3)^2
for large ℓ.

## 3. Closed nowhere-dense polynomial relation sets

Fix a finite enhanced label set I, a nonzero polynomial P over ℂ
in |I| variables, and its total degree D.

Define
  Z_P={c:P((V_i(c))_(i∈I))=0}.

Continuity from §1 makes Z_P closed.

The finite coefficient-row theorem from CS08 gives, beyond every
prefix length L, |I| digit positions ℓ₁,...,ℓ_d for which the coefficient
matrix (C_i(ℓ_j)) is invertible. The diagonal digit normalization
1/denom(b,ℓ_j+1) preserves invertibility.

Choose those positions so far out that every alphabet exceeds D.
On any cylinder fixing an arbitrary initial prefix, freeze all
unselected digits. The selected digits vary over a Cartesian grid
with more than D values in each coordinate. The induced affine map
from the selected digit variables to the I-readout vector is invertible.
Thus P composed with this affine map is a nonzero polynomial of total
degree D, and cannot vanish on the entire grid.

Therefore every nonempty cylinder contains a code outside Z_P.
So Z_P has empty interior. Since it is closed, Z_P is nowhere dense.

## 4. Countable fusion

The set of finite enhanced labels (χ,k,m,q) is countable. The
polynomial ring over a countable field K in countably many variables
is countable because every polynomial has finite support.

Enumerate all nonzero such polynomials P₁,P₂,... . Each zero set
Z_(P_j) is closed nowhere dense. By the Baire category theorem, the
complement
  G = C(b,σ) \\ ⋃_j Z_(P_j)
is a dense Gδ set.

Every code c∈G has the full enhanced family
  {V_(χ,k,m,q)(c)}
algebraically independent over K.

This is stronger in parameter selection than a single perfect-set
extraction: it gives a residual set of good codes. A perfect Cantor
subset can then be selected inside any nonempty perfect code-space
region by the standard perfect-set construction for dense Gδ subsets
of a perfect Polish space.

For the multiblock Royal Court objective, one additionally enumerates
all finite parameter tuples and all nonzero polynomials in their
enhanced coordinates. The blockwise late-digit argument gives the
same nowhere-density conclusion on finite products of code spaces.
The countable product fusion then supplies a perfect parameter set
with joint independence across parameters and enhanced labels.

## 5. Evidence and limits

The uniform convergence, continuity, alphabet growth, and finite-grid
nowhere-density arguments close the positive-σ analytical/topological
adapter on paper, assuming the finite coefficient-row lemma in CS08.

This does not make the frozen Royal Court theorem stronger automatically.
A new CS08 theorem statement and Lean integration into the CS04 fusion
are required.

At σ=0 the alphabet can remain binary, so §3's grid argument does not
apply. The σ=0 derivative-enhanced fiber problem remains WX.

No FDSP₂ positive-t germ independence is specialized to t=0 here.
The values are separately treated as concrete analytic evaluations at
t=1 and s=0.

No differential algebraic independence over ℂ(s), no P-admission, and
no OZDI conclusion is asserted.

No Lean compilation, worker submission, or kernel verification is claimed.
