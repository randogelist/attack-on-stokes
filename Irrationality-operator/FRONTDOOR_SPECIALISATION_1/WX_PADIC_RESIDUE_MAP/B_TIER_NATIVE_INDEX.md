# WX01 — B-Tier Native Package Index

**Endpoint:** WX01 / WX_PADIC_RESIDUE_MAP  
**Repository:** randogelist/attack-on-stokes  
**Branch:** main  
**Package:** Irrationality-operator / FrontdoorSpecialisation1 (opt-in Lake library)  
**Status:** B-Tier indexed derivation prepared; the source-to-matrix construction and its rank bound remain open.  
**Compilation status:** Uncompiled. No Lean, Lake, kernel audit, or CI execution was performed.

## 0. Scope and package contract

This index is limited to WX01. The parent FRONTDOOR theorem and the other specialization endpoints are unchanged.

The package configuration records:

- Lean toolchain: 4.33.0.
- Native dependency: NativeMathlib433 at ../LeanCutout/NativeMathlib/Mathlib433.
- NativeMathlib433 source directory: ../MMSMFoundation.
- NativeMathlib433 lake manifest: no external package dependencies.
- FrontdoorSpecialisation1: opt-in library; the existing default target FamilyCertificate is unchanged.
- Provider workflow observation: randogelist/workflows-paradise at 286f544daf68c3dbb0aba5f3493f105d92157d78. This is a read-only observation, not a provider-pin adoption.

The current shared carrier in Core_uncompiled.lean is

\[
V_h=\mathbb Q[x]_{\le 7h}
\cong \mathbb Q^{7h+1},
\qquad
\operatorname{Coeff}(h)=\operatorname{Fin}(7h+1)\to\mathbb Q.
\]

Thus the specialization currently uses \(K=7h\). If WX01 is later generalized to arbitrary K, its carrier should be generalized explicitly rather than silently identifying K with 7h.

## 1. Existing WX01 interface and its exact gaps

Input_uncompiled.lean currently declares:

- rowCount p h;
- pole p h i;
- jetOrder p h i;
- residueMatrix p h i j over \(\mathbb Q\);
- leadingValuation p h i j over \(\mathbb Z\);
- valuation_exact, asserting that every nonzero matrix entry has the supplied leadingValuation.

The current residueKernel is defined by exact rational equalities
\[
\sum_j R_{p,h}(i,j)v_j=0.
\]
That is the correct kind of kernel for a \(\mathbb Q\)-subspace.

The interface is not yet a construction. In particular:

1. pole and jetOrder are unconstrained source labels;
2. residueMatrix is not required to be the matrix of the named pole/jet functionals;
3. no source-specific coefficient of a principal part is recorded;
4. leadingValuation is arbitrary data, rather than a formula derived from the source;
5. no rank, codimension, or real scalar-extension theorem is present;
6. the interface has no relation tuple, weight tuple, or auxiliary truncation parameter. Those parameters are needed if the selected source functional is one of the relation-dependent multi-pole functionals in Theorems 5.7 or 6.9.

The first construction task is therefore to identify the exact source functional and make the matrix a theorem-derived object, not an unconstrained field.

## 2. Native package index

### N01 — NativeMathlib433 package

**Package:** NativeMathlib433  
**Configuration:** LeanCutout/NativeMathlib/Mathlib433/lakefile.toml  
**Source root:** LeanCutout/NativeMathlib/MMSMFoundation  
**Role:** Pinned native mathematical library for all WX01 formalization.

The IrrationalityOperator manifest requires this package by local path. Its manifest has an empty package list. This gives a self-contained source dependency for the modules below.

### N02 — Rational p-adic valuation

**Module:** Mathlib.NumberTheory.Padics.PadicVal.Basic  
**Source:** NativeMathlib/MMSMFoundation/Mathlib/NumberTheory/Padics/PadicVal/Basic.lean

Verified declarations include:

- padicValRat : ℕ → ℚ → ℤ;
- padicValRat_def;
- padicValRat.of_int;
- padicValRat.of_nat;
- padicValRat.multiplicity_sub_multiplicity;
- padicValRat.defn;
- padicValRat.mul;
- padicValRat.pow;
- padicValRat.inv;
- padicValRat.div;
- padicValRat.add_eq_min;
- one_le_padicValNat_of_dvd;
- dvd_iff_padicValNat_ne_zero.

Use: encode exact valuations of rational principal-part coefficients and prove their numerator/denominator valuation formulas.

The source definition is \(\mathbb Z\)-valued and is defined by the valuation of the rational numerator minus that of its denominator. It defaults to zero at q=0 or p=1. The PrimeFamily contract supplies prime p with p≥11, so the p=1 exceptional case is excluded. Nonzero-entry hypotheses must still be retained.

### N03 — Matrix and linear-map correspondence

**Module:** Mathlib.LinearAlgebra.Matrix.ToLin  
**Source:** NativeMathlib/MMSMFoundation/Mathlib/LinearAlgebra/Matrix/ToLin.lean

Verified declarations include:

- Matrix.toLin';
- Matrix.toLin'_apply;
- Matrix.toLin'_apply';
- Matrix.ker_mulVecLin_eq_bot_iff;
- Matrix.range_mulVecLin;
- Matrix.mulVecLin.

Use: turn the exact rational residue matrix into a \(\mathbb Q\)-linear map
\[
R_{p,K}:\mathbb Q^{K+1}\longrightarrow\mathbb Q^{r_{p,K}},
\]
and identify the kernel used by WX02.

### N04 — Matrix rank

**Module:** Mathlib.LinearAlgebra.Matrix.Rank  
**Source:** NativeMathlib/MMSMFoundation/Mathlib/LinearAlgebra/Matrix/Rank.lean

Verified declarations include:

- Matrix.rank;
- Matrix.rank_le_width;
- Matrix.rank_submatrix_le;
- Matrix.rank_of_det_ne_zero;
- Matrix.rank_mul_le;
- Matrix.rank_transpose.

Matrix.rank is defined through the finite dimension of the range of the corresponding mulVec linear map.

Use: bound the rank by the number of columns and, after transposition, by the number of rows; use nonzero minors only when a lower-rank statement is actually required. A nonzero determinant proves a lower bound on rank, not the upper bound on rank needed for a large kernel.

### N05 — Rank-nullity and subspace dimension

**Module:** Mathlib.LinearAlgebra.Dimension.RankNullity  
**Source:** NativeMathlib/MMSMFoundation/Mathlib/LinearAlgebra/Dimension/RankNullity.lean

Verified declarations include:

- LinearMap.rank_range_add_rank_ker;
- LinearMap.lift_rank_range_add_rank_ker;
- Submodule.rank_sup_add_rank_inf_eq;
- Submodule.rank_add_le_rank_add_rank;
- Submodule.finrank_quotient_add_finrank.

Use: convert the matrix-rank bound into an exact kernel-dimension or codimension statement. The submodule identity is also the native route for the later intersection estimate in WX02.

### N06 — Finite-dimensional dimension API

**Module:** Mathlib.LinearAlgebra.Dimension.Finrank  
**Source:** NativeMathlib/MMSMFoundation/Mathlib/LinearAlgebra/Dimension/Finrank.lean

Verified declarations include:

- Module.finrank;
- LinearEquiv.finrank_eq;
- LinearMap.finrank_range_of_inj;
- finrank_eq_of_rank_eq.

Use: state all finite-dimensional bounds in natural-number dimensions and transport dimensions across linear equivalences.

### N07 — Existing FRONTDOOR package context

**Modules:** Frontdoor.Definitions and Frontdoor.CodingMeasureEdge  
**Source:** Irrationality-operator/Frontdoor/

The shared specialization Core imports Frontdoor.CodingMeasureEdge. These modules supply the already established FRONTDOOR coding context. They do not supply the p-adic pole rows, their valuations, or the WX01 rank bound. They are context, not a substitute for the arithmetic construction.

### Recommended direct WX01 imports

After the shared Core is separated from its umbrella import, the minimal direct mathematical imports to test are:

~~~lean
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
~~~

This is an import plan only. No imports were changed and no compilation is claimed.

## 3. Source theorem index

The uploaded source is Zetahyperbolic (3) (1) (1).pdf. The theorem statements below are source inputs; they are not Lean-verified by this index.

### S01 — Theorem 5.1: weight-seven two-variable Beukers moments

For the two-variable Beukers measure, the diagonal moments are
\[
\zeta(7)-H_r^{(7)},
\]
and the off-diagonal moments are rational:
\[
M_{r,t}^{(7)}
=
\frac{H_r^{(6)}-H_t^{(6)}}{6(r-t)}
\qquad(r\ne t).
\]

Use: exact rational coefficient source for the weight-seven moment pencil. This is the natural source for a rational version of the Beukers matrix.

### S02 — Theorem 6.1: divided-difference p-adic valuation law

For p≥11 in the outer range
\[
K/2<p\le K,
\]
the source gives exact valuation \(-7\) for the specified off-diagonal entries joining indices in the same residue class modulo p.

The leading local 2-by-2 block is
\[
L_p=
\begin{pmatrix}
0&1/6\\
1/6&-1
\end{pmatrix},
\qquad
\det L_p=-1/36.
\]
Since p≥11, its determinant is a p-adic unit.

Use: exact local valuation and local nondegeneracy input. It does not define the global map \(\mathfrak r_{p,K}\), and its outer-range hypothesis does not provide a fixed-p, K-to-infinity sequence.

### S03 — Theorem 5.7: double-pole functional

The source defines a rational linear functional \(L_n(P)\) from the partial fractions at poles \(-k\), with terms involving
\[
P(-k),\qquad P'(-k).
\]
Its coefficients depend on an integer relation \(a\zeta(5)+b\zeta(6)=c\), with b nonzero. Under the theorem's prime and congruence hypotheses, the associated determinant has an exact negative q-adic valuation.

Under its stated hypotheses, with q>max(|b|,11), q congruent to 1 modulo 9, m=(q-1)/9, and n=2m, the associated determinant satisfies v_q(J_{2m})=-36m. Use: a concrete two-jet, multi-pole candidate. It is relation-dependent, so its relation coefficients and n must be represented in the WX01 data if this is the chosen source.

### S04 — Theorem 6.9(1): triple-pole functional

The source uses three consecutive weights and a triple-pole local expansion, hence three jet levels. Its nonvanishing result assumes a relation
\[
a_0\zeta(s)+a_1\zeta(s+1)+a_2\zeta(s+2)=c,
\quad s\in\{3,4\},\quad a_2\ne0.
\]

Under q>max(|a_2|,13), q congruent to 1 modulo 9, m=(q-1)/9, and n=2m, the determinant satisfies v_q(J_{2m}^{(3)})=-3(s+3)m. Use: a three-jet candidate and a source of exact p-adic determinant valuations. It is not automatically a weight-seven, relation-independent WX01 map.

### S05 — Theorem 6.9(2): simultaneous multi-weight double-pole functional

The source extends the double-pole functional to a finite tuple of weights and gives an exact p-adic determinant valuation when the top-weight coefficient is nonzero.

Under q>max(|a_1|,...,|a_d|,s_d+5), q congruent to 1 modulo 9, m=(q-1)/9, and n=2m, the determinant satisfies v_q(J_{2m}^{[s]})=-6s_d m=-3s_d n. Use: a possible parameterized multi-weight source. The weight tuple and coefficient tuple are part of the mathematical data and cannot be omitted from the formal interface.

### S06 — Theorem 6.7: multi-weight two-variable Beukers/Krein pencil

This theorem supplies a multi-weight two-variable measure, a pencil, a Krein decomposition, positive and negative polynomial subspaces, and a prime-scale determinant statement under its stated linear-relation hypothesis.

Under the theorem's relation hypothesis and q>max(|a_1|,...,|a_k|,2m^*+3), with K=2q-1 and h=q, the source gives v_q(Delta_{A_q}^{[a]}(c))=-(2m^*+1)q. Use: a possible multi-weight extension of the two-variable Beukers architecture. It is not itself a pole/jet coordinate map.

### S07 — Theorem 6.3(2): positive polynomial subspace

The source constructs a rational positive subspace \(V_K^+\) with dimension at least h in the K=7h setup.

Use: downstream in WX02, after WX01 has supplied an actual rational kernel and a codimension bound. It cannot be used to define the residue map.

### S08 — Theorem 6.10(2): height control

The source gives a vanishing quadratic growth statement for the derivative determinant under polynomial coefficient-height bounds.

Use: later height control. It does not establish the WX01 residue map or its rank.

### S09 — Section 7, Open Problems (2) and (3)

The source explicitly proposes combining p-adic residue-annihilating subspaces with the positive Krein cone. It also distinguishes the weight-seven p-adic distribution barrier from the higher-multiplicity multi-pole route.

Use: motivation for this specialization. This is explicitly a research direction, not a theorem already supplied by the paper.

## 4. Source-alignment gate

The phrase “multi-pole Beukers functional” must be tied to one exact source object before the Lean matrix can be instantiated.

There are three distinct structures in the source:

1. The weight-seven two-variable moment pencil of Theorems 5.1 and 6.1. It supplies rational off-diagonal moments and local p-adic 2-by-2 blocks, but not a double- or triple-jet functional.
2. The relation-dependent one-variable double/triple-pole functionals of Theorems 5.7 and 6.9. They supply explicit pole/jet data, but carry relation coefficients, weights, and truncation parameters.
3. The multi-weight two-variable Beukers/Krein construction of Theorem 6.7. It supplies a multi-weight pencil and positive/negative cones, but not the same pole/jet coordinate map.

The current WX01 type has only p and h as parameters. It therefore cannot yet encode the full source data of Theorems 5.7 or 6.9. If one of those functionals is selected, the relation/weight tuple and the n-to-K relation must be added explicitly. If Theorem 6.1 is selected instead, the pole and jet labels must be derived from its local block construction rather than treated as arbitrary labels.

There is also a rationality mismatch in Core_uncompiled.lean: harmonic is rational, but beukersEntry and beukersMatrix are currently real-valued. WX01's residueMatrix is rational and cannot be obtained by applying padicValRat to the real matrix. Add a rational source matrix, or define the local rational functional directly, and then prove its real cast agrees with the existing real pencil.

A suitable rational counterpart to the current monomial entry is
\[
B_{\mathbb Q}(z;r,t)=
\begin{cases}
z-H_r^{(7)},&r=t,\\[2mm]
\dfrac{H_r^{(6)}-H_t^{(6)}}{6(r-t)},&r\ne t,
\end{cases}
\]
with z rational for the p-adic evaluation stage. Its real cast should agree with beukersEntry. This fixes the rational moment source; it does not, by itself, select the multi-pole residue rows.

## 5. Candidate exact pole/jet operator

The following is the correct shape of a construction, not a claim that the source coefficients have already been identified.

Choose a finite index set \(I_{p,K}\) of selected leading principal-part coordinates. For each \(i\in I_{p,K}\), specify:

- an actual rational pole \(\lambda_i\);
- a finite jet range;
- exact rational principal-part coefficients \(c_{i,\ell}\).

For
\[
A(x)=\sum_{j=0}^{K}v_jx^j,
\]
define
\[
\mathfrak r_{p,K}(A)_i
=
\sum_{\ell=0}^{m_i}c_{i,\ell}A^{(\ell)}(\lambda_i).
\]
The corresponding matrix entries are
\[
R_{p,K}(i,j)
=
\sum_{\ell=0}^{\min(m_i,j)}
c_{i,\ell}\frac{j!}{(j-\ell)!}\lambda_i^{j-\ell}.
\]

Once the coefficients are obtained from the exact partial-fraction expansion, this gives a rational linear map
\[
\mathfrak r_{p,K}:\mathbb Q[x]_{\le K}\to\mathbb Q^{I_{p,K}}.
\]
Its p-adic valuations are then statements about the exact rational entries.

If the exact source coordinates naturally lie in \(\mathbb Q_p\), the map is still \(\mathbb Q\)-linear because \(\mathbb Q\subset\mathbb Q_p\). Reduction modulo p, however, takes values in \(\mathbb F_p\) and does not define a \(\mathbb Q\)-linear map. The kernel required by WX02 must be the exact rational kernel (or the kernel of the Q-linear map into a Q-vector space), not merely a congruence kernel on an integer lattice.

The current fields pole and jetOrder do not record the coefficients \(c_{i,\ell}\). A source-faithful interface needs those coefficients, or a theorem defining each matrix row from the named source functional.

## 6. B-Tier derivation chain

| Index | Required statement | Native support | Status |
|---|---|---|---|
| WX01.1 | Fix the exact source functional and its parameters | Theorems 5.1, 5.7, 6.1, 6.7, 6.9 | Open selection gate |
| WX01.2 | Define the finite pole/jet index set \(I_{p,K}\) | Source partial fractions | Open |
| WX01.3 | Derive every rational row from exact principal-part coefficients | Rational polynomial algebra | Open |
| WX01.4 | Prove exact p-adic valuations of nonzero row entries | PadicVal.Basic plus source valuation formulas | Open |
| WX01.5 | Prove Q-linearity and identify the exact kernel | Matrix.ToLin | Available route; theorem not written |
| WX01.6 | Prove rank/codimension and kernel dimension | Matrix.Rank and Dimension.RankNullity | Available route; quantitative source bound open |
| WX01.7 | Prove compatibility with the real polynomial coefficient space | Rational row reduction and rank preservation under Q-to-R extension | New bridge; open |
| WX01.8 | Export the codimension estimate to WX02 | Dimension.RankNullity | Downstream; not part of WX01 closure |

## 7. Rank and codimension calculation required by WX02

Let r be the number of selected residue rows and let
\[
R_{p,K}\in M_{r,K+1}(\mathbb Q).
\]
For \(C_{p,K}=\ker R_{p,K}\), rank-nullity gives
\[
\dim_{\mathbb Q}C_{p,K}
=
K+1-\operatorname{rank}_{\mathbb Q}(R_{p,K}),
\qquad
\operatorname{codim}C_{p,K}
=
\operatorname{rank}_{\mathbb Q}(R_{p,K})
\le r.
\]

Theorem 6.3(2) supplies \(\dim V_K^+\ge h\) in the K=7h setup. Hence
\[
\dim(V_K^+\cap C_{p,K})
\ge
\dim V_K^+-\operatorname{codim}C_{p,K}
\ge
h-\operatorname{rank}(R_{p,K})
\ge h-r.
\]

A sufficient quantitative gate for a positive linear-dimensional intersection is therefore
\[
r_{p,K}\le (1-\varepsilon_p)h
\]
for some \(\varepsilon_p>0\) and all sufficiently large admissible K. Then
\[
\dim(V_K^+\cap C_{p,K})
\ge \varepsilon_p h
=\frac{\varepsilon_p}{7}K.
\]

This is only a sufficient row-count route. A sharper proof may exploit dependencies among rows and establish a rank bound strictly better than the raw row count.

The direction of the estimate matters:

- a nonzero determinant of a selected minor proves a lower bound on matrix rank;
- WX02 needs an upper bound on the rank/codimension of the residue map;
- Theorem 6.1's invertible local 2-by-2 block is a nondegeneracy fact, not a positive-kernel-dimension theorem;
- Theorem 5.7 and 6.9 determinant nonvanishing statements do not, without an additional argument, bound the rank of the WX01 residue map from above.

The real compatibility statement must also be proved. For the rational matrix R, define \(R_{\mathbb R}\) by casting its entries to \(\mathbb R\). The required conclusion is
\[
\ker_{\mathbb R}(R_{\mathbb R})
=
\operatorname{span}_{\mathbb R}
\bigl(\ker_{\mathbb Q}(R)\bigr).
\]
A direct proof can use rational row reduction: all pivots and free-variable relations are rational, and the same reduced matrix remains valid after the injective field embedding \(\mathbb Q\hookrightarrow\mathbb R\). This is a new bridge to prove; it is not asserted by the current WX01 structure.

## 8. B-Tier status and next gate

**Established at source/configuration level:**

- the exact opt-in specialization package and its NativeMathlib433 dependency;
- the native p-adic valuation, matrix, rank, and rank-nullity modules;
- the current WX01 data structure and rational-kernel definition;
- the weight-seven rational moment formula and the source's local p-adic block;
- the distinct double-pole, triple-pole, and multi-weight source architectures.

**Still open:**

1. select the exact source functional for WX01;
2. add all source parameters and exact pole/jet coefficients;
3. derive the rational residue matrix from those coefficients;
4. prove its exact entrywise p-adic valuation formulas;
5. prove a useful upper bound on its rank/codimension;
6. prove the Q-to-R kernel compatibility.

**B-Tier conclusion:** the native formalization route is indexed and the kernel/rank part has a concrete library path. WX01 itself is not closed: the missing mathematical object is the source-derived residue operator, and the critical quantitative obligation is its rank upper bound. No theorem, compilation, or A-Tier evidence is promoted by this index.
