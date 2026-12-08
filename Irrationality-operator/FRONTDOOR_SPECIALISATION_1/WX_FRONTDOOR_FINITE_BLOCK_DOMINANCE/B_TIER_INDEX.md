# WX06 — B-Tier indexed native-package map

**Endpoint:** WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE  
**Folder:** Irrationality-operator/FRONTDOOR_SPECIALISATION_1/WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE  
**Parent target:** FRONTDOOR_T3_PRIME_LOCAL_RESOLVENT_ALGEBRAIC_INDEPENDENCE  
**Classification:** B-Tier derivation; source index only; WX06 not Lean-verified.

## Canonical implementation

See [ASSEMBLY.md](ASSEMBLY.md) for the numbered supplications and the
[public facade](main-endpoints/Endpoint_uncompiled.lean). The original
index below is retained as the native-source and proof-plan record.
The new implementation uses the sharper existing native inequality
denom_sq_le_twice_ratio; its two explicitly remaining proof obligations are
WX06BlockPolynomial and WX06BlockResampling. All new Lean sources are uncompiled.

## 0. Placement in FRONTDOOR_SPECIALISATION_1

The specialization has three shared root modules:

- Core_uncompiled.lean — prime family, Beukers pencil, digit deformation, response, scalar tests and covariance matrix.
- Main_uncompiled.lean — mandatory WX01–WX08 receiver and conditional T3 assembly.
- MainAX_uncompiled.lean — optional WX09 AX-family identification layer.

The mandatory dependency order is WX01–WX08. WX09 is optional and is not a prerequisite for WX06.

| Index | Folder | Responsibility |
|---:|---|---|
| 01 | WX_PADIC_RESIDUE_MAP | Exact p-adic residue map |
| 02 | WX_KREIN_PADIC_INTERSECTION | Positive-Krein/residue-kernel intersection |
| 03 | WX_FIXED_PRIME_SCALING | Growing truncations for each fixed prime |
| 04 | WX_PRIME_LOCAL_SPECTRAL_LIMIT | Prime-local limiting measures |
| 05 | WX_PRIME_COVARIANCE_MOMENT_RANK | Predetermined late block with nonzero covariance determinant |
| **06** | **WX_FRONTDOOR_FINITE_BLOCK_DOMINANCE** | **Local dominance, denominator clearing, finite-grid bound and Fubini** |
| 07 | WX_FUNCTION_SPECIALISATION | Scalar evaluations to functional relations |
| 08 | WX_FRONTDOOR_HAUSDORFF_TRANSFER | Product-null to critical-Hausdorff-null transfer |
| 09 | WX_AX_PRIME_FAMILY_IDENTIFICATION | Optional registered AX-family identification |

WX06 consumes WX05 and the actual FRONTDOOR code law. It supplies the quantitative estimate used by scalar_bad_null in its own input file. WX07 is downstream. This assignment does not alter the parent theorem, WX05, WX07, or the optional AX layer.

## 1. Exact WX06 interface being discharged

The existing Input_uncompiled.lean defines

\[
\operatorname{gridBound}(P,T,m)
=\operatorname{ENNReal.ofReal}
\left(\frac{d\,\deg(Q)}{m}\right),
\]

where \(d=T.1\), \(Q=T.2.2.2.1\), and polyDegree Q is the total monomial degree used by Core_uncompiled.lean.

The structure has exactly three fields:

1. alphabet_growth:
   for every interior parameter \(0<s<1\), the FRONTDOOR alphabets are eventually at least any prescribed \(m\);

2. grid_small:
   \(d\deg(Q)/m\) can be made smaller than any prescribed positive ENNReal threshold;

3. probability_bound:
   for every WX05 RankBlock witness with selected block \(J\), and every \(m\) below all selected alphabet sizes,
   \[
   \operatorname{codeLaw}_{b,s}
      \bigl(\operatorname{scalarBad}(P,\nu,b,s,T)\bigr)
   \le \operatorname{gridBound}(P,T,m).
   \]

The existing theorem scalar_bad_null already combines these three fields with WX05. Thus WX06 does not need to re-prove the countable exceptional-set assembly or the T3 receiver. Its task is to construct the three fields with no additional research axiom.

## 2. Indexed native-package register

The following packages are the first reuse layer. A native work pass is cited only where the repository's FRONTDOOR admission record contains a matching request and result. A source module or a Mathlib declaration is not by itself a WX06 proof.

### N01 — Uniform finite digit laws and countable product

**Native package:** Frontdoor.CodingMeasureEdge

Relevant declarations:

- DigitCode
- digitLaw
- digitLaw_singleton
- codeLaw
- codeCylinder_mass
- Measure.infinitePi_pi as used by the cylinder proof.

The coordinate law is uniform on Fin (alphabet b s j). A digit value \(r\in\{1,\ldots,M_j\}\) therefore has probability \(1/M_j\). The source also establishes exact finite-prefix cylinder masses.

**Native evidence:** target +Frontdoor.CodingMeasureEdge:leanArts, request frontdoor-edge-codingmeasure-20261206-r2-e05, run 47698172841, worker Leaner-05, exit 0. The earlier failed attempt is retained in the admission record; the later request is the successful one.

**WX06 use:** identify the selected \(d\)-coordinate law as a product of independent uniform finite laws. This supplies the denominator \(\prod_i M_{J_i}(s)\) in the finite-grid probability.

### N02 — Finite coordinate grids and prefix counting

**Native packages:**

- Frontdoor.PrefixGridEdge
- Frontdoor.NativeCodingMeasure

Relevant declarations:

- intersectingPrefixes_card_le
- codeLaw_prefix_union_le
- codingMeasure_grid_bound

**Native evidence:** +Frontdoor.PrefixGridEdge:leanArts passed in run 47698172841 on worker Leaner-09; +Frontdoor.NativeCodingMeasure:leanArts passed in run 47698892630 on worker Leaner-05.

**WX06 use:** these are not the Schwartz–Zippel proof itself. They establish that the parent code law is an actual countable product law and that finite digit cylinders have the expected uniform masses. The new proof must additionally split an arbitrary injective block J:Fin(d)→Nat from its complement.

### N03 — Alphabet lower bounds and denominator recurrence

**Native packages:**

- Frontdoor.DenominatorEdge
- Frontdoor.AlphabetEdge
- Frontdoor.CubicGrowthEdge
- Frontdoor.WeightAdmissionEdge

Relevant declarations include:

- denom_step and denom_step_cast;
- cubic_ratio_cutoff_mul and cubic_cutoff;
- alphabet_ge_two_of_cutoff;
- weight_monotone.

**Native evidence:** AlphabetEdge passed in run 47691255964; CubicGrowthEdge and WeightAdmissionEdge passed in run 47691843536. The DenominatorEdge source was built as a dependency of the successful PrefixEdge target.

**WX06 use:** base positivity, exact denominator recurrence, and the natural cutoff lower bound needed by the eventual alphabet estimate.

### N04 — Interior clipping and power bounds

**Native packages:**

- Frontdoor.InteriorWeightEdge
- Frontdoor.EventualClippingEdge
- Frontdoor.GeometricGrowthEdge

Relevant declarations:

- eventual_interior_clipping;
- eventual_weight_eq_ceil;
- weight_rpow_mul_bounds_of_clipping;
- eventual_coverWidth_power_bounds;
- denominator geometric growth and its shifted variants.

**Native evidence:** InteriorWeightEdge passed in run 47693746925; EventualClippingEdge passed in run 47694605174. The geometric-growth target also has a successful receipt in run 47693746925.

**WX06 use:** for fixed \(0<s<1\), put
\[
\theta_s=\frac{2(1-s)}{1+2s}<2.
\]
The eventual ceiling identity gives \(w_j(s)\le 2q_j^{\theta_s}\) for large \(j\), where \(q_j=\operatorname{denom}(b,j)\). The exact ratio formula, together with \(q_j\to\infty\), gives a quadratic lower bound for \(r_j=\operatorname{ratio}(b,j)\). Hence
\[
\operatorname{alphabet}(b,s,j)
=\left\lfloor\frac{r_j}{w_j(s)}\right\rfloor
\longrightarrow\infty.
\]
The final lower-bound constants and natural-number rounding remain to be written in the WX06 proof; the required asymptotic ingredients are already present in native FRONTDOOR sources.

### N05 — Uniform digit-series majorants

**Native package:** Frontdoor.VariableTailEdge

Relevant declarations:

- variableTerm_le_weight_denom;
- variableTerm_shift_le_geometric;
- variableTail_bounds;
- value_sub_finitePrefix_bounds.

**Native evidence:** target +Frontdoor.VariableTailEdge:leanArts passed in run 47695217420 on worker Leaner-09.

**WX06 use:** a uniform summable majorant for the digit deformation. This is the natural route to continuity/measurability of the code-to-response map and to finite-block replacement identities. The required response-integral continuity lemma is not already exported by this package and remains a WX06 bridge.

### N06 — Multivariate polynomial representation, evaluation and degree

**Pinned native foundation:** NativeMathlib433, whose lakefile.toml uses MMSMFoundation as the Mathlib source tree. The foundation is pinned to Lean 4.33.0 and Mathlib revision db584cd6d46c92f209a44c0f1c829460d327499d.

Relevant modules and declarations:

- Mathlib.Algebra.MvPolynomial.Basic: MvPolynomial.C, MvPolynomial.X, support and coefficient representation;
- Mathlib.Algebra.MvPolynomial.Eval: eval₂, eval, eval₂_mul, eval₂_pow, eval₂_sum, eval₂_prod;
- Mathlib.Algebra.MvPolynomial.Degrees: degreeOf, totalDegree, degreeOf_le_totalDegree, totalDegree_mul, totalDegree_pow;
- Mathlib.Algebra.MvPolynomial.PDeriv: pderiv_X_self, pderiv_X_of_ne, pderiv_mul, pderiv_pow, pderiv_map.

**WX06 use:** QPoly in Core_uncompiled.lean is the sparse finitely-supported coefficient representation of a multivariate polynomial. The existing evalQPoly and polyDegree must be connected to MvPolynomial.eval and MvPolynomial.totalDegree. This is a definitional/finite-sum bridge, not a new arithmetic research input.

### N07 — Local inverse function theorem

**Pinned native module:** Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv.

Relevant declarations:

- HasStrictFDerivAt.toOpenPartialHomeomorph;
- HasStrictFDerivAt.map_nhds_eq_of_equiv;
- HasStrictFDerivAt.eventually_right_inverse;
- HasStrictFDerivAt.to_localInverse.

The module turns an invertible strict derivative into a local open homeomorphism.

**WX06 use:** after the covariance-matrix derivative identity is established, the WX05 determinant premise gives an invertible derivative for the real d-coordinate block map. The local inverse theorem then gives an open subset in its image. A nonzero polynomial cannot vanish on that entire open image.

The derivative matrix must first be packaged as a continuous linear equivalence. The matrix determinant hypothesis alone is not yet a Lean HasStrictFDerivAt proof.

### N08 — Sharp multivariate Schwartz–Zippel

**Pinned native module:** Mathlib.Algebra.MvPolynomial.SchwartzZippel.

Primary declaration:

MvPolynomial.schwartz_zippel_sup_sum.

For a nonzero polynomial P and coordinate-wise finite sets S_i, its zero fraction is bounded by the supremum, over monomials m in the support, of
\[
\sum_i \frac{m_i}{|S_i|}.
\]

Also available:

- MvPolynomial.schwartz_zippel_sum_degreeOf;
- MvPolynomial.schwartz_zippel_totalDegree.

**Important choice:** use schwartz_zippel_sup_sum, not the coarser sum-of-coordinate-degrees bound. If every |S_i|≥m, then for every supported monomial,
\[
\sum_i \frac{m_i}{|S_i|}
\le \frac{\sum_i m_i}{m}
\le \frac{\operatorname{totalDegree}(P)}{m}.
\]
This preserves the current gridBound scale. The schwartz_zippel_sum_degreeOf route can lose an extra factor of d unless stronger coordinate-degree information is proved.

### N09 — Product-measure splitting and Fubini

**Pinned native modules:**

- Mathlib.Probability.ProductMeasure;
- Mathlib.MeasureTheory.Measure.Prod;
- Mathlib.MeasureTheory.Integral.Prod;
- Mathlib.MeasureTheory.Integral.Pi.

Relevant APIs include:

- Measure.infinitePi_pi;
- Measure.infinitePi_map_restrict;
- Measure.infinitePi_map_eval;
- Measure.prod_apply;
- MeasureTheory.integral_prod.

**WX06 use:** factor the product code law into the selected finite block J and its complementary coordinates, then integrate the finite-block Schwartz–Zippel bound over the complement. The invariance of RankBlock under changes to the selected coordinates must be proved from replaceBlock. A measurable-event proof for scalarBad is also required; a measure bound cannot be justified by writing Fubini before measurability and integrability are established.

## 3. Indexed B-Tier derivation chain

The native package list supports the following ordered proof plan.

### B6.1 — Finite block coordinateization

Fix d, an injective prime tuple v:Fin(d)→P, a rational x>1, and a WX05 block J:Fin(d)→Nat. For a frozen complement, write the selected real digit coefficients as u₀,…,u_{d−1}.

The actual finite grid in coordinate i is
\[
S_i=
\left\{
\frac{r}{q_{J_i+1}}:
1\le r\le M_{J_i}(s)
\right\},
\quad
q_j=\operatorname{denom}(b,j),\quad
M_j(s)=\operatorname{alphabet}(b,s,j).
\]
Prove #S_i = M_{J_i}(s) using injectivity of the rational scaling map. This identifies the finite digit block with the product grid to which Schwartz–Zippel applies.

### B6.2 — Affine numerator and denominator

For a fixed prime coordinate v_i, freeze all coefficients outside J. The deformation is affine in each selected coefficient and jointly affine in the block:
\[
m_i(u)=A_{i,0}+\sum_{\ell<d}A_{i,\ell}u_\ell,
\qquad
n_i(u)=B_{i,0}+\sum_{\ell<d}B_{i,\ell}u_\ell,
\]
where the variable coefficients are the corresponding moments
\[
A_{i,\ell}=\int t^{J_\ell+1}\,d\nu_{v_i}(t),
\qquad
B_{i,\ell}=\int \frac{t^{J_\ell+1}}{x-t}\,d\nu_{v_i}(t).
\]
Thus the real response coordinate is
\[
F_i(u)=\frac{n_i(u)}{m_i(u)}.
\]

The constants A_{i,0},B_{i,0} depend on the frozen complement. This affine representation must be proved from deformation and the integral definitions in Core_uncompiled.lean.

### B6.3 — Exact covariance/Jacobian identity

Differentiate the quotient:
\[
\frac{\partial F_i}{\partial u_\ell}
=
\frac{B_{i,\ell}-F_i(u)A_{i,\ell}}{m_i(u)}
=
\frac{1}{m_i(u)}
\int t^{J_\ell+1}
\left(\frac1{x-t}-F_i(u)\right)d\nu_{v_i}(t).
\]
This is exactly the entry covarianceMatrix from Core_uncompiled.lean.

The complex response used by scalarEval must also be shown to equal the complex cast of realResponse at real x>1. This is necessary because WX05 records a real covariance matrix while the scalar polynomial receiver evaluates complex responses.

### B6.4 — Nonzero Jacobian gives an open image

WX05 supplies, for almost every frozen code complement, a block point u_* with all required masses positive and
\[
\det D F(u_*)\ne0.
\]
Use N07 to show that F maps a neighborhood of u_* onto a neighborhood of F(u_*).

For every nonzero Q in Q[X₀,…,X_{d−1}], prove that Q∘F is not identically zero. A useful way to avoid a separate polynomial identity theorem is to combine the open-image result with N08: a nonzero polynomial cannot vanish on a product grid of arbitrarily large finite cardinality contained in a nonempty open box.

The d=0 case is separate and trivial: the scalar polynomial is a nonzero constant. Do not send it through a positive-dimensional inverse-function argument.

### B6.5 — Clear denominators and retain the correct degree

Let D=deg Q. With F_i=n_i/m_i, define
\[
P(u)=\left(\prod_{i<d}m_i(u)^D\right)
Q\left(\frac{n_0(u)}{m_0(u)},\ldots,
       \frac{n_{d-1}(u)}{m_{d-1}(u)}\right).
\]
After expansion, P is a multivariate polynomial over R. Each m_i,n_i is affine, so
\[
\operatorname{totalDegree}(P)\le dD.
\]
The nonidentity result in B6.4 gives P≠0.

The denominator is positive at every actual digit-grid point by the WX04 mass_positive field. WX05's witness positivity at only one real point is not a substitute for positivity at all grid points.

### B6.6 — Apply the sharp Schwartz–Zippel bound

Use N08 with the coordinate-dependent sets S_i. Since |S_i|=M_{J_i}(s)≥m, every monomial exponent vector α in P satisfies
\[
\sum_i\frac{\alpha_i}{|S_i|}
\le\frac{\sum_i\alpha_i}{m}
\le\frac{\operatorname{totalDegree}(P)}m
\le\frac{dD}{m}.
\]
Therefore the fraction of finite-block digit assignments satisfying the polynomial relation is at most dD/m, exactly the current gridBound scale.

### B6.7 — Lift the finite-block bound through the product code law

Use N01 and N09 to split codeLaw into the selected coordinates and their complement. Since replaceBlock overwrites all coordinates in J, the WX05 existence-of-a-witness property is invariant under changes to the selected block. The WX05 almost-everywhere premise therefore descends to almost every complementary assignment.

For each such complement, B6.4–B6.6 give the conditional finite-grid bound. Integrate it over the complement to obtain the probability_bound field.

This step must include:
- measurability of scalarBad;
- the exact finite-coordinate product decomposition for an arbitrary injective J;
- invariance of the WX05 RankBlock property under selected-coordinate replacement;
- the Fubini/Tonelli hypotheses.

### B6.8 — Prove alphabet_growth

Combine N03–N05. For fixed 0<s<1, the exponent θ_s is strictly below two, the actual clipped weight is eventually the prescribed ceiling, and the denominator/ratio grows quadratically in q_j. Conclude
\[
\forall m\;\exists n\;\forall j\ge n,\quad
m\le M_j(s).
\]
The remaining Lean work is the explicit lower-bound and natural-number rounding chain; no prime-distribution input is involved.

### B6.9 — Prove grid_small

For fixed scalar test T, its dimension d and degree D are finite. Given ε>0, choose a positive natural m with dD/m<ε, treating D=0 separately if convenient. This is an Archimedean estimate and requires no research input.

### B6.10 — Existing scalar-null receiver

Once B6.7–B6.9 instantiate the three WX06 fields, the existing theorem scalar_bad_null derives
\[
\operatorname{codeLaw}_{b,s}
(\operatorname{scalarBad}(P,\nu,b,s,T))=0
\]
from WX05 and WX06. The countable union and function-level specialization remain in WX07/Main; they are outside this folder's assignment.

## 4. Interface and proof risks to keep explicit

1. **WX04 must be used when constructing WX06.** The response denominators need positivity for every actual digit code, not just at the WX05 witness point. The current WX04 interface already provides mass_positive for every code and prime. A construction theorem for WX06 should therefore accept the WX04 witness as an argument even though the resulting proposition remains indexed by P and ν.

2. **Real/complex response identification is required.** scalarEval uses complex response values at rational real x>1, whereas covarianceMatrix is real. Prove the cast identity before claiming that the WX05 determinant is the Jacobian of the map used by the scalar polynomial.

3. **Measurability is not automatic from a pointwise formula.** Prove continuity or measurability of the code-to-response map using the actual uniform digit-series majorant. Then scalarBad is measurable as a zero-set.

4. **Use the sharp Schwartz–Zippel theorem.** The weaker schwartz_zippel_sum_degreeOf estimate can lose an extra factor of d. The schwartz_zippel_sup_sum estimate matches gridBound exactly through total degree.

5. **The block is fixed before sampling.** Do not choose J after seeing the complementary digits. The fixed-block quantifier is already part of WX05 and is essential to the product-measure/Fubini argument.

6. **No AX identification is needed here.** WX06 uses the concrete measures and rank witness supplied by WX04/WX05. WX09's optional AX family identification must not be used as a substitute for the finite-block proof.

## 5. Evidence boundary

The parent theorem NumberTheory.Frontdoor.frontdoor_native has its own native work-pass and strict A-Tier evidence. That evidence is not evidence for this specialization or for WX06.

The FRONTDOOR native admission record contains successful work checks for the supporting packages listed above, each bound to its own source commit, target and worker. The current WX06 Input_uncompiled.lean remains an uncompiled interface. No WX06 compiler request, native work pass, kernel audit, final certification, database admission or publication is claimed here.

No global axiom is added. Every unresolved step remains a proof obligation or an explicit dependency on WX04/WX05.
