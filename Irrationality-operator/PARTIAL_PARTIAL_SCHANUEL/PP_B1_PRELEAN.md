# PP-B1 — paired functional independence: PRELEAN

Status: partial derivation complete; full joint PP-B1 remains OPEN and is not PRELEAN ADMISSIBLE.
Target: PARTIAL_PARTIAL_SCHANUEL.
Input: FDSP2_HYPERTRANSCENDENCE_GERMS and the common-domain branch holomorphy results.

## 1. What the existing anchor actually gives

For every k, the branch germs f_k are algebraically independent over C as a subfamily of FDSP2_HYPERTRANSCENDENCE_GERMS. In particular each f_k is nonconstant. The anchor does not contain exp(f_k), so it does not establish joint independence of all pairs (f_k, exp(f_k)).

## 2. A provable local paired theorem

Claim: if U⊂C is connected and open and f:U→C is holomorphic and nonconstant, then f and exp(f) are algebraically independent over C.

Proof. Suppose P(f(z), exp(f(z)))=0 for a polynomial P(X,Y)∈C[X,Y]. Since f is nonconstant and holomorphic, the open mapping theorem says f(U) contains a nonempty open subset V⊂C. Thus the entire function F(w)=P(w,exp(w)) vanishes on V and hence identically on C.

Write P(X,Y)=Σ_{j=0}^m p_j(X)Y^j, with p_m≠0. Then

  Σ_{j=0}^m p_j(w) exp(jw)=0 for all w∈C.

Set w=t real and divide by exp(mt):

  p_m(t) = -Σ_{j<m} p_j(t) exp(-(m-j)t).

The right-hand side tends to zero as t→+∞, because each polynomial times a decaying exponential tends to zero. Therefore p_m(t)→0. A nonzero polynomial cannot tend to zero at +∞. Contradiction. (If m=0, the identity p₀=0 is already impossible.)

Consequently P=0. This proves AlgebraicIndependent C (fun b => if b then exp(f) else f) for the two-element family.

## 3. Application to each FDSP₂ branch

For each k, the existing branchGerms_independent theorem implies branchGerm k is nonconstant: an algebraically independent singleton cannot be algebraic over C, while a constant germ is algebraic over C.

BranchHolomorphy supplies a holomorphic representative on Dρ. Since Dρ is connected, if that representative were constant then its right-half-plane germ would be constant, contradicting singleton algebraic independence.

Applying §2 gives, for each fixed k, algebraic independence over C of the pair (f_k, exp(f_k)) as analytic functions/germs on the connected domain.

This is a genuine PP-B1 subresult, but only pair-by-pair.

## 4. Why this does not prove full paired-family independence

Pairwise algebraic independence does not imply joint algebraic independence across different k. Even algebraic independence of the whole family (f_k) does not suffice.

Counterexample pattern: let f₁(z)=z and f₂(z)=Log(1+exp(z)) on a sufficiently small simply connected domain avoiding zeros of 1+exp(z), with a fixed analytic logarithm branch. Then f₁ and f₂ can be algebraically independent over C, while

  exp(f₂)=1+exp(f₁),

so the four-element family {f₁, exp(f₁), f₂, exp(f₂)} is algebraically dependent.

Thus no valid argument can infer full PP-B1 merely from FDSP2_HYPERTRANSCENDENCE_GERMS plus individual nonconstancy.

## 5. Revised PP-B1 decomposition

- PP-B1a: for every k, the pair (f_k, exp(f_k)) is algebraically independent over C. On-paper derivation complete; Lean implementation and pinned API audit remain.
- PP-B1b: the full family {f_k, exp(f_k): k∈N} is jointly algebraically independent over C. OPEN; requires an additional structural theorem about the particular FDSP₂ functions.

PP-B1a is enough for a weaker target asserting simultaneous pairwise numerical independence (each pair separately) outside one countable exceptional set. It is not enough for the current full PARTIAL_PARTIAL_SCHANUEL target, which demands joint independence of all 2|I| observations for every finite I.

## 6. Next formalization route

1. Prove a reusable theorem `analytic_pair_exp_algebraicIndependent`: nonconstant `AnalyticOnNhd` function on a connected open complex domain gives algebraic independence of f and exp∘f over C.
2. Extract nonconstancy of each branch function from `branchGerms_independent` and analytic identity transfer.
3. Instantiate the theorem for every k.
4. Separately investigate PP-B1b using FDSP₂-specific asymptotic/shift structure. Do not use the single-derivation Ax theorem as if its rank were n; its rank contribution is at most one.
5. Do not mark full PP-B1 PRELEAN ADMISSIBLE until PP-B1b is proved.

## 7. Evidence status

No CI submission in this step. No native verification. No bridge closure signal. Full target remains A-Tierable-potential.
## 8. Strongest currently defensible replacement target: pairwise numerical Schanuel

The full PP target asks for joint independence across all k. PP-B1b is open. Do not block all progress on it: the pairwise theorem PP-B1a supports a distinct weaker target.

Define PAIRWISE_PARTIAL_SCHANUEL as follows. There is one countable E⊂Dρ such that for every s∈Dρ\\E and every k∈ℕ,

  AlgebraicIndependent ℚ (fun b : Bool => if b then exp(f_k(s)) else f_k(s)).

Equivalently, for every k,

  trdeg_ℚ ℚ(f_k(s), exp(f_k(s))) = 2.

### Proof of one common exceptional set

Index tests by pairs (k,P), where k∈ℕ and P∈MvPolynomial (Fin 2) ℚ is nonzero. This index type is countable: ℕ is countable and the rational polynomial type in two variables is countable. For each (k,P), define

  g_(k,P)(s) = P(f_k(s), exp(f_k(s))).

Branch holomorphy and closure of analytic functions under polynomial evaluation make g_(k,P) analytic on Dρ. PP-B1a says the pair (f_k,exp(f_k)) is algebraically independent over ℂ as analytic functions, so every nonzero rational P gives a function g_(k,P) that is not identically zero. Its zero set is discrete and countable. The countable union over (k,P) is countable. Outside that union, no nonzero rational polynomial vanishes at any pair, which is exactly algebraic independence over ℚ for every k simultaneously.

This argument uses the existing analytic-zero and polynomial-countability infrastructure, but the current `rational_polynomial_exclusion_complete` is indexed by a single countable observation family and all polynomials in that family. Here the index is a countable disjoint union of per-k two-variable polynomial spaces. A small adapter lemma or an equivalent `Countable` instance/encoding is required.

### Why it is strictly weaker

PAIRWISE_PARTIAL_SCHANUEL does not imply full PARTIAL_PARTIAL_SCHANUEL. It proves each two-element pair independently, but it does not rule out polynomial relations involving observations from distinct indices.

## 9. PP-B1b structural avenues — none currently proved

Potential routes specific to the FDSP₂ shifts:

1. **Asymptotic separation:** derive uniform expansions of f_k(σ+it) as the real part tends to +∞, with coefficients carrying distinct phase characters n^{-2πiρk}. Then show a finite polynomial relation among f_k and exp(f_k) has a uniquely dominant asymptotic term. This requires a rigorous ordering/noncancellation theorem; distinct phases alone are insufficient.
2. **Differential-algebraic route:** use D(exp f_k)=exp(f_k)Df_k and prove an appropriate multi-function Ax-type inequality. The ordinary one-derivation Ax theorem contributes derivative-matrix rank at most one, so it cannot by itself yield the full 2|I| independence.
3. **Exponential-polynomial independence:** prove that the specific FDSP₂ functions satisfy no nontrivial algebraic relation P(f_1,…,f_n,exp f_1,…,exp f_n)=0. This is essentially PP-B1b itself and needs an independent structural argument, not a restatement.

At present no one of these routes is complete. Do not label PP-B1b PRELEAN ADMISSIBLE.

## 10. Updated decision

- PP-B1a: complete on-paper proof for each individual pair; Lean formalization and pinned API audit remain.
- PAIRWISE_PARTIAL_SCHANUEL: A-Tierable-potential, with a complete exceptional-set proof plan conditional only on PP-B1a and the already developed analytic-zero machinery.
- PP-B1b: OPEN.
- Full PARTIAL_PARTIAL_SCHANUEL: A-Tierable-potential, not PRELEAN ADMISSIBLE.

Next implementation unit: create a dedicated pairwise target and formalize the generic theorem `nonconstant_analytic_pair_exp_algInd`, then construct the countable exceptional set indexed by (k,P). Keep it separate from the full paired-family target.
## 11. Pairwise specialization source prepared

`../PARTIAL_PARTIAL_SCHANUEL/PairwiseSpecialization.lean` now defines the two-observation family indexed by `Fin 2`, proves polynomial evaluation holomorphy using the existing structural-induction lemma, and constructs one countable exceptional set for all branch indices k and all nonzero rational two-variable polynomials.

The only nontriviality premise is explicit:

  ∀ k P, P ≠ 0 → ∃ s ∈ Dρ, P(f_k(s), exp(f_k(s))) ≠ 0.

This premise is exactly the pairwise functional algebraic-independence obligation. It is not inferred from the existing branch-value independence theorem. The construction indexes tests by `ℕ × {P // P ≠ 0}`, making the test family countable.

Thus the source isolates the remaining proof obligation cleanly: prove pairwise analytic independence for each k, then instantiate `hNonzero`. The common-exceptional-set step is already assembled conditionally.

PRELEAN status: the pairwise specialization assembly is structurally prepared, but not yet admissible for CI because the pairwise analytic independence theorem has not yet been formalized in Lean and the new source has not been checked against the exact Lake target. No CI admission or closure signal.
## 12. Refined proof of the pairwise analytic lemma

Let U be connected and open and f:U→ℂ analytic and nonconstant. Suppose P(f,exp∘f)=0 on U for P∈ℂ[X,Y].

Write P(X,Y)=Σ_{j=0}^m p_j(X)Y^j. Define the entire exponential polynomial F(w)=Σ p_j(w)e^{jw}. Since f is nonconstant analytic, `AnalyticOnNhd.is_constant_or_isOpen` (pinned Mathlib 4.33, `Mathlib.Analysis.Complex.OpenMapping`) makes f an open map on U. Therefore f(U) is a nonempty open set. The relation gives F=0 on f(U), and the analytic identity theorem on ℂ gives F≡0.

To prove the exponential-polynomial independence without an asymptotic estimate, use the differential operator L_m = d/dw − m. For a term p(w)e^{jw},

  L_m(p(w)e^{jw}) = (p'(w)+(j-m)p(w))e^{jw}.

For j=m this lowers the polynomial degree by one and hence L_m^(deg p_m+1) kills the top term p_m(w)e^{mw}. For j<m, the operator p↦p'+(j-m)p is injective on ℂ[w]: if p≠0, its leading coefficient is multiplied by the nonzero scalar (j-m), so the output is nonzero and has the same degree. Thus applying L_m^(deg p_m+1) to F≡0 produces a relation with one fewer exponential frequency and nonzero transformed coefficients. Induction on the number of nonzero p_j forces all coefficients to vanish, contradiction.

This is a cleaner algebraic proof than the earlier positive-real-axis limit argument. It makes no unproved assertion about cancellation of asymptotic phases.

## 13. Lean formalization decomposition

Split the analytic lemma into three independent declarations:

1. `expPolynomial_eq_zero_forces_coefficients_zero`: for finitely many distinct natural frequencies j and polynomial coefficients p_j, if Σ p_j(w) * exp((j:ℂ)*w)=0 for all w, then every p_j=0. Formalize the differential operator argument above. Use `deriv_exp_mul` and polynomial degree/leading coefficient lemmas; exact names must be checked on the pinned Mathlib commit.
2. `analytic_nonconstant_image_open`: from `AnalyticOnNhd ℂ f U`, `IsPreconnected U`, and nonconstancy, obtain `IsOpen (f '' U)` using `AnalyticOnNhd.is_constant_or_isOpen`.
3. `analytic_pair_exp_algInd`: use `MvPolynomial.induction_on` to reduce a polynomial relation to an exponential polynomial F(f)=0; open mapping makes F vanish on an open set, the identity theorem extends it to all ℂ, and item 1 forces P=0.

Do not write a purported complete Lean proof using `fun_prop` alone: the difficult part is item 1, the exponential-polynomial linear independence argument.

## 14. Exact pinned API confirmation

The pinned source `Mathlib/Analysis/Complex/OpenMapping.lean` at Mathlib commit db584cd6d46c92f209a44c0f1c829460d327499d contains:

  theorem AnalyticOnNhd.is_constant_or_isOpen (hg : AnalyticOnNhd ℂ g U) (hU : IsPreconnected U) : (∃ w, ∀ z ∈ U, g z = w) ∨ ∀ s ⊆ U, IsOpen s → IsOpen (g '' s)

This is sufficient for the open-mapping step on the connected branch domain. The corresponding identity theorem is `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` (also identified in the pinned API).

The exponential-polynomial differential-operator lemma has not yet been formalized or API-audited. Therefore PP-B1a remains an on-paper theorem, not PRELEAN ADMISSIBLE.

## 15. Lake and CI boundary

`PairwiseSpecialization.lean` currently proves the common-exceptional-set construction conditional on `hNonzero`, but the module is not yet registered in a dedicated opt-in Lake library. Do not admit it as if it proved the pairwise nontriviality premise. First add the generic analytic pair theorem and derive `hNonzero` for every nonzero rational polynomial from it. Then register a dedicated pairwise target and assess PRELEAN admissibility.
## 16. PairExponential.lean theorem boundary

Created `PairExponential.lean` and registered it in the opt-in `PairwisePartialSchanuel` Lake library. It contains:

- `ExpPolynomialIndependence`: the exact finite-frequency exponential-polynomial theorem required by the differential-operator proof.
- `AnalyticPairExpIndependence`: the generic nonconstant analytic pair theorem stated as a Prop target, not assumed as an axiom.
- `analytic_nonconstant_open_map`: proved directly from the pinned `AnalyticOnNhd.is_constant_or_isOpen` API.
- `expPolynomial_analytic`: analyticity of the finite exponential-polynomial composition.

Important evidence boundary: the two independence declarations are targets, not proofs. No `sorry`, `admit`, or global axiom is used. The module therefore does not yet prove PP-B1a.

## 17. PairwiseSpecialization source correction

Corrected the polynomial subtype projection in the test evaluator: the index is `ℕ × {P : MvPolynomial (Fin 2) ℚ // P ≠ 0}`, so evaluation must use `t.2.1`, not the subtype value `t.2`. This is a static source correction, not a native-verified result.

## 18. Current PRELEAN decision

Pairwise specialization remains conditional on the nontriviality of every polynomial test. The generic pair theorem is not yet proved because `ExpPolynomialIndependence` remains the principal open formalization obligation. The open-mapping component is proved and uses the pinned API.

Status: **PRELEAN IN PROGRESS; not admissible for CI.** Do not submit the target until the exponential-polynomial theorem is proved or a verified pinned Mathlib theorem discharges it. No closure signal.
## 19. Branch nonconstancy transfer is now reduced

For each k, `branchGerms_independent` already gives algebraic independence of the singleton right-half-plane germ. A constant function has a constant germ, and every constant germ is algebraic over ℂ. Hence the right-half-plane germ is nonconstant.

The common branch domain Dρ is a right half-plane `{s | 1 < s.re + ρ log ρ}`. Its filter contains a right-half-plane tail: for every fixed shift threshold A, eventually `A < s.re` along `rightHalf`. Therefore, if the analytic representative were constant on all Dρ, its restriction to that tail would give a constant rightHalf germ, contradiction.

Thus the nonconstancy input to the open mapping theorem is available from the existing FDSP2 germ anchor plus the tail inclusion. This is a separate, relatively elementary Lean lemma; it does not supply the exponential-polynomial independence theorem.

## 20. Refined exponential-polynomial induction — formal proof obligations

Represent a finite relation with distinct natural frequencies by a finite support `S : Finset ℕ` and coefficients `p : ℕ → Polynomial ℂ`, with each `p j ≠ 0` for j∈S:

  F(w) = Σ j∈S, (p j).eval w * exp ((j:ℂ)*w).

Choose m=max S and r=(p m).natDegree+1. Repeated differentiation of `p(w)e^{jw}` gives

  d^r/dw^r (p(w)e^{jw}) = ((D + j)^r p)(w) * e^{jw},

where D is polynomial differentiation. For j=m, applying (D−m)^r to the original term is more directly expressed as

  (d/dw − m)^r (p(w)e^{jw}) = p.derivative^[r](w) * e^{mw} = 0.

For j<m, define T_j(p)=p.derivative + (j-m)•p. Its leading coefficient is `(j-m) * leadingCoeff(p)`, so T_j(p)≠0 and `natDegree (T_j p)=natDegree p`. Hence T_j^[r](p) remains nonzero. The transformed identity has support S\{m}, contradicting minimality of |S|.

Formalization should avoid `Fin (m+1)` with zero coefficients, because the earlier interface incorrectly required every coefficient to be nonzero. Use a finite support set and a coefficient function with explicit nonzero hypotheses on that support. This handles sparse polynomials and the constant-frequency case uniformly.

Required Lean helper lemmas:
- `deriv_exp_frequency`: derivative of `w ↦ p.eval w * exp ((j:ℂ)*w)` equals `(p.derivative.eval w + (j:ℂ)*p.eval w) * exp ((j:ℂ)*w)`.
- `deriv_exp_frequency_iterate`: iterate the operator `T_j` for repeated derivatives.
- `leadingCoeff_T_ne_zero`: if j≠m and p≠0, then `T_j p≠0` and its degree is unchanged.
- `kill_top_frequency`: `T_m^[p.natDegree+1] p = 0`.
- `expPolynomial_support_shrinks`: applying `(d/dw−m)^[r]` to a zero exponential polynomial yields a zero exponential polynomial supported on S.erase m, with all remaining coefficients nonzero.

The induction on finite support then proves the exponential-polynomial independence lemma.

## 21. Alternative proof route: real-axis dominance

After the open mapping and identity theorem, F(w)=0 for all complex w. Set w=t∈ℝ and divide by e^{mt}:

  p_m(t) = -Σ_{j<m} p_j(t)e^{-(m-j)t}.

Each right-hand term tends to zero as t→∞. Thus p_m(t)→0, impossible for nonzero p_m. This is shorter on paper, but Lean requires a polynomial-versus-exponential asymptotic lemma. The differential-operator proof is algebraic and avoids analytic estimates, so it remains the preferred formal route.

## 22. Revised PRELEAN status

- Open-mapping theorem: implemented against the pinned API.
- Entire composition analyticity: implemented.
- Branch nonconstancy transfer: proof route reduced to the right-tail filter inclusion; Lean lemma not yet written.
- Exponential-polynomial independence: complete finite-support induction plan; Lean helper lemmas not yet written.
- Pairwise algebraic independence: follows from the preceding two items; not yet implemented.
- Pairwise numerical specialization: conditional source exists; still needs integration with the proved nontriviality theorem.

Assessment remains PRELEAN IN PROGRESS, not PRELEAN ADMISSIBLE. No CI submission and no closure signal.
## 23. Polynomial elimination algebra module

Created `ExpPolynomialAlgebra.lean` and registered it in the opt-in `PairwisePartialSchanuel` Lake library.

Implemented declarations:
- `expFrequencyStep`: the polynomial coefficient transformation `p' + C(j-m)*p` induced by `d/dw-m`.
- `expFrequencyStep_top`: at the top frequency the transformation is exactly ordinary polynomial differentiation.
- `iterate_derivative_kills`: uses the exact pinned Mathlib theorem `Polynomial.iterate_derivative_eq_zero` to kill a polynomial after more than its degree many derivatives.
- `expFrequencyStep_natDegree`: proves that for j<m, the transformed coefficient has the same natDegree. The proof splits off constant polynomials; for positive degree it uses `natDegree_derivative_lt` and `natDegree_add_eq_left_of_natDegree_lt`.
- `expFrequencyStep_ne_zero`: derives nonvanishing of every lower-frequency transformed coefficient.

These are algebraic coefficient lemmas only. The analytic identity `L_m(p(w)e^{jw}) = (p'+(j-m)p)e^{jw}`, its iterated form, and the finite-support induction assembling `ExpPolynomialIndependence` remain to be formalized. No native build has been run.

## 24. Revised PP-B1 progress

- Open mapping: implemented.
- Entire composition analyticity: implemented.
- Polynomial coefficient operator: implemented.
- Top-frequency killing at polynomial level: implemented.
- Lower-frequency degree preservation/nonvanishing: implemented.
- Derivative action on exponential-polynomial terms: OPEN.
- Iterated action and support reduction: OPEN.
- Full exponential-polynomial independence: OPEN.

Status remains PRELEAN IN PROGRESS, not PRELEAN ADMISSIBLE. No CI request or closure signal.
## 25. Publication and native submission

`ExpPolynomialAlgebra.lean` is published and registered through the isolated opt-in Lake library `PairExpAlgebraCheck`, keeping the existing default target unchanged.

Immutable native work request: `ppsch-expalg-d94cb8a-e01-r1`.
Scheduler repository: `randogelist/test`, branch `main`.
Source repository: `randogelist/attack-on-stokes`.
Source commit: `d94cb8a4df93da978abfffefdeea177c0905fa74`.
Package: `Irrationality-operator`.
Target: `+PairExpAlgebraCheck:leanArts`.
Assigned worker: `leaner-e-01`.
Request publication commit: `8e39aa43ee6e6f1a5d4e75e6e45db4e722b38ef4`.

A one-shot workflow lookup for the request publication commit returned no associated run. Execution state is therefore UNKNOWN; no polling or retry was performed. This is a scoped native work check of the coefficient-algebra module only, not a check of the full PP-B1 analytic theorem.

No `!=!` closure signal. The exponential-polynomial independence theorem and the analytic derivative/support-reduction bridge remain open.
## 26. Analytic derivative identity implemented

`ExpPolynomialAlgebra.lean` now includes `hasDerivAt_expFrequency` and `deriv_expFrequency`.

For each polynomial p and integer frequencies j,m, the pointwise product/chain-rule calculation is formalized through:

  d/dw [p(w) exp(jw)] = [p'(w)+j p(w)] exp(jw).

Equivalently, with `expFrequencyStep j m p = p' +(j-m)p`,

  (d/dw - m)[p(w) exp(jw)] = (expFrequencyStep j m p)(w) exp(jw).

The proof uses the pinned `Polynomial.hasDerivAt`, `Complex.hasDerivAt_exp`, `hasDerivAt_const_mul`, and `HasDerivAt.mul` APIs. This establishes the one-step analytic bridge at the level of an individual frequency.

## 27. Remaining iteration and finite-sum work

Still required:
1. Prove the corresponding identity for a finite sum over S using `HasDerivAt.fun_sum`.
2. Iterate the operator `(deriv - m)` and show the coefficient at frequency j is `expFrequencyStep j m` iterated r times.
3. At j=m, use `iterate_derivative_kills` to eliminate the top coefficient.
4. At j<m, use `expFrequencyStep_ne_zero` repeatedly to preserve nonzero coefficients.
5. Reindex the resulting identity over `S.erase m` and complete induction on `S.card`.

The current module contains the one-frequency derivative identity but not yet the finite-sum iteration or support-shrinking theorem. The previously submitted isolated target commit predates this latest derivative addition, so it does not cover this new declaration. Do not treat it as verified.

Current assessment: PRELEAN IN PROGRESS. The new derivative declaration has not yet been statically validated by native CI. No new submission or closure signal.
## 28. Finite-sum and iterated operator bridge implemented

`ExpPolynomialAlgebra.lean` now includes:

- `deriv_expPolynomial_sum`: differentiates a finite exponential-polynomial sum termwise using the pinned `HasDerivAt.fun_sum` API.
- `deriv_sub_frequency_expPolynomial_sum`: proves that d/dw−m acts termwise on the finite sum and produces the transformed coefficient family.
- `expPolynomial`: packages a finite-support exponential polynomial as a function.
- `expEliminationOperator`: packages the analytic operator g↦g'−mg.
- `expEliminationOperator_expPolynomial`: one-step correspondence between the analytic operator and the coefficient transformation.
- `iterate_expEliminationOperator_expPolynomial`: iterated correspondence, preserving the finite support.
- `iterate_top_frequency`: iterated top-frequency transformation agrees with iterated polynomial differentiation.
- `iterate_lower_frequency_ne_zero`: every lower-frequency coefficient remains nonzero under any finite number of transformations.

The finite-sum derivative API was checked against pinned Mathlib 4.33 `Mathlib/Analysis/Calculus/Deriv/Add.lean`, specifically `HasDerivAt.fun_sum` and `deriv_fun_sum`. The exponential chain rule uses `Complex.hasDerivAt_exp`; polynomial evaluation uses `Polynomial.hasDerivAt`.

## 29. Remaining support-shrink step

For a finite nonempty support S, choose a maximal frequency m∈S and let r=(p m).natDegree+1. The iterated correspondence plus `iterate_top_frequency` proves the transformed coefficient at m is zero. For every j∈S with j<m, `iterate_lower_frequency_ne_zero` proves the transformed coefficient remains nonzero. The remaining work is to formalize the finite-set maximum interface and rewrite the transformed sum over S as a sum over S.erase m. Then induction on S.card proves `ExpPolynomialIndependence`.

Current source contains no `sorry`, `admit`, or global axiom. This update has not been natively compiled. PRELEAN remains in progress; no CI submission or closure signal.
## 30. Finite-support reduction theorem prepared

`ExpPolynomialAlgebra.lean` now includes `iterate_family_apply`, which commutes a coordinatewise coefficient transformation with iteration, and `expPolynomial_support_reduction`.

For nonempty finite S, choose m=max S and r=natDegree(p m)+1. The theorem packages q as the r-fold coefficient transformation and proves:

- q(m)=0 by the top-frequency derivative-killing theorem;
- q(j)≠0 for every j∈S.erase m by iterated lower-frequency nonvanishing;
- the transformed exponential polynomial equals the sum over S.erase m by `Finset.sum_erase_add`.

This is the exact support-shrink lemma needed by the induction on |S|. The final induction proving `ExpPolynomialIndependence` is still not assembled; the support reduction theorem is a component, not the finished theorem.

## 31. Native admission R2

The updated `ExpPolynomialAlgebra.lean` and isolated Lake target `PairExpAlgebraCheck` were published and admitted for native checking.

- Request: `ppsch-expalg-da57ba2-e01-r2`.
- Source: `randogelist/attack-on-stokes` commit `da57ba2d5f2b817ba175465ce242ef55d0e40851`.
- Scheduler request publication commit: `4e38f06fe23d20d728b21fb3feb4616b29b140c8`.
- Package: `Irrationality-operator`.
- Target: `+PairExpAlgebraCheck:leanArts`.
- Worker: `leaner-e-01`.

The one-shot lookup found no associated workflow run. Execution is UNKNOWN; no polling or retry was performed. This request is a scoped compiler work check for the algebra/support-reduction module only. It does not prove the final exponential-polynomial independence theorem or close PP-B1a.

Current assessment: the finite-support reduction is PRELEAN-assembled and admitted for native diagnostics. Full PP-B1 remains open pending native diagnostics, final support-card induction, and open-mapping/identity transfer assembly. No `!=!` closure signal.
## 32. R2 diagnostic: source/Lake commit mismatch

Request `ppsch-expalg-da57ba2-e01-r2` failed before Lean elaboration. The native log reports `error: unknown module PairExpAlgebraCheck`. The source commit bound to R2 (`da57ba2…`) predates the Lakefile commit that registered the isolated library. This is a submission-binding/configuration failure, not a Lean theorem diagnostic.

## 33. R3 resubmission with exact Lake registration

Published immutable request `ppsch-expalg-8beeaad-e01-r3`.
- Source commit: `8beeaad82a2806bbab5ba4d7eb7b428a32b9bc7c`.
- Request publication commit: `197515a666538f822d3200a6ebbc25e9147efa8e`.
- Package: `Irrationality-operator`.
- Target: `+PairExpAlgebraCheck:leanArts`.
- Worker: `leaner-e-01`.

The exact source commit was checked to contain both the `PairExpAlgebraCheck` Lake library and its `ExpPolynomialAlgebra` glob. The associated workflow run `50182762960` was observed `in_progress` in a one-shot lookup. No polling/retry was performed.

## 34. Zero-relation transfer lemma prepared

Added `iterate_expEliminationOperator_eq_zero` and `expPolynomial_relation_erases_max`. These transfer an identically zero exponential-polynomial relation through the iterated differential operator and then use the support-reduction equality to obtain an identically zero relation on `S.erase m`.

This still does not complete the induction proving `ExpPolynomialIndependence`: a nontrivial base case for singleton support and the strong induction assembly remain. The helper addition is newer than R3's frozen source commit and is not included in that request.

Status: PRELEAN IN PROGRESS. R2 failure is diagnosed; R3 is running. No native theorem pass or closure signal.
## 35. CI correction: target must name the Lean module

R3 (`ppsch-expalg-8beeaad-e01-r3`) reached the native worker but failed in the cache-probe phase with `error: unknown module PairExpAlgebraCheck`. The isolated `lean_lib` existed in the Lake configuration, but the CI request target parser expects a Lean module target, not a Lake library name. Thus `+PairExpAlgebraCheck:leanArts` was the wrong target form.

**CORRECTION:** The request target is now the exact module `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`, while retaining the `PairExpAlgebraCheck` library registration as the isolated build grouping.

## 36. Corrected R4 request

- Request: `ppsch-expalg-6d0ad3e-e01-r4`.
- Source commit: `6d0ad3ea50532fe04c3863cf857b78cc0734575e`.
- Request publication commit: `a39f48ff29704934abb50c0b29eaafa9b4399389`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

The exact source readback confirms that the module is present, the Lake library glob includes it, and the latest support-relation transfer lemma is included. The initial workflow lookup for the request publication commit returned no run; execution state is UNKNOWN. No polling or retry was performed.

R4 is the first request with the corrected module-target syntax. A successful result will check this module only. It will not establish the final `ExpPolynomialIndependence` theorem, which remains a named proposition rather than a proved theorem.
## 37. Strong-induction assembly prepared

`ExpPolynomialAlgebra.lean` now includes the singleton-support base case and a candidate `expPolynomial_independence_proved` using strong induction on `S.card`.

Supporting base case: `polynomial_ne_zero_has_nonzero_eval` uses the pinned infinite-field polynomial root bound; `expPolynomial_singleton_ne_zero` combines a nonzero polynomial evaluation with `Complex.exp_ne_zero`.

The induction step uses `expPolynomial_relation_erases_max` and recurses on `S.erase m`. The erasure nonemptiness argument is reduced to `Finset.card_erase_of_mem` and the assumption `S.card ≠ 1`.

Static review caught and corrected a substantive mismatch: the coordinatewise iteration lemma must allow a different coefficient map at each frequency (`G : ℕ → Polynomial ℂ → Polynomial ℂ`), because `expFrequencyStep j m` depends on j. The lemma was generalized accordingly. The strict inequality `j<m` is now taken directly from `j≤max(S)` and `j≠max(S)`.

These are source-level corrections only. The new strong-induction declaration and recent support-reduction code have not yet been natively compiled. In particular, exact elaboration of `Finset.strongInductionOn`, the local `let` reductions, and the sum-erasure rewrites remains to be confirmed by Lean.

## 38. R4 execution observation

R4 request `ppsch-expalg-6d0ad3e-e01-r4` is bound to source `6d0ad3ea50532fe04c3863cf857b78cc0734575e` and the corrected exact module target. Its workflow run `50182973329` was still `queued` at the last one-shot observation. This request predates the new strong-induction source and therefore does not check it.

Current decision: PRELEAN IN PROGRESS; no new CI admission for the strong-induction revision. The finite-support induction candidate is now written, but not verified. Do not mark ExpPolynomialIndependence closed until native compilation and mathematical audit both succeed.
## 39. Strong-induction source consistency audit

Static review found a type mismatch: the earlier `ExpPolynomialIndependence` proposition was expressed using `Fin (m+1)`, while the completed induction was over arbitrary finite supports `S : Finset ℕ`. The proposition has now been corrected to the finite-support formulation matching `expPolynomial_independence_proved`.

A second namespace collision was found: `PairExponential.lean` had declared another, incompatible `ExpPolynomialIndependence`. That duplicate has been removed; the module now imports and uses the canonical finite-support declaration from `ExpPolynomialAlgebra.lean`.

Static source checks confirm: the canonical proposition and proof theorem now have matching finite-support interfaces; the singleton base case, support-reduction lemma, and strong-induction assembly are present; no `sorry`, `admit`, or global `axiom` appears in the algebra module.

These are source consistency checks, not Lean elaboration. The exact proof still needs native compilation. In particular, check the pinned signatures/elaboration of `Polynomial.iterate_derivative_eq_zero`, `Finset.strongInductionOn`, the local-let reductions in the induction step, and `Finset.sum_erase_add` rewrites.

## 40. R4 execution state

One-shot workflow observation for R4 (`ppsch-expalg-6d0ad3e-e01-r4`, publication commit `a39f48ff29704934abb50c0b29eaafa9b4399389`) returned run `50182973329` in progress. Its frozen source is `6d0ad3e…`, before the finite-support strong induction and the two source consistency corrections. Therefore even a successful R4 build will not verify the current `main` revision.

Current assessment: finite-support induction is now fully assembled as a Lean source candidate, but PRELEAN ADMISSIBLE remains withheld pending pinned API audit and native elaboration of a fresh exact-source request. No new request submitted in this prelean pass and no `!=!` closure signal.
## 41. Corrected exact-module admission R5

Published immutable request `ppsch-expalg-e839a9e-e01-r5` for the current source revision.

- Source commit: `e839a9e6f7fbf1e51829a54c0df220c1436e9b69`.
- Request publication commit: `f14a9c14bd87fdba5f663743845d3e870046e188`.
- Repository: `randogelist/attack-on-stokes`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

Pre-submission checks confirmed that the exact source contains the finite-support induction theorem, the Lake configuration registers its module, and the algebra module contains no `sorry`, `admit`, or global `axiom`.

The one-shot workflow lookup for the request publication commit returned no associated run. Execution is UNKNOWN; no polling or duplicate submission was performed.

R4 remains a separate immutable request against an older source. Its earlier target was corrected in R5; R4 cannot verify the current source.

Current state: PRELEAN source submitted for native diagnostics. No native result observed and no `!=!` closure signal.
## 42. R5 native diagnostics

R5 (`ppsch-expalg-e839a9e-e01-r5`) reached native Lean compilation and failed with exit code 1. This is the first actual theorem elaboration diagnostic for the module. The main errors were:

- Lines 35/58: `exact_mod_cast (ne_of_lt hjm)` was being cast across Nat subtraction notation, producing `Int.subNatNat`; corrected by first proving inequality of the coerced naturals and then using `sub_ne_zero`.
- Lines 37/43: polynomial `natDegree` addition rewrite had the wrong summand orientation; corrected by commuting the summands before applying `natDegree_add_eq_left_of_natDegree_lt` and simplifying the nonzero scalar factor.
- Line 80: `Polynomial.hasDerivAt` was unavailable because `Mathlib.Analysis.Calculus.Deriv.Polynomial` was not imported; added the exact pinned module.
- Line 84: the product/chain-rule algebra normalization did not close; remains subject to the next native diagnostic.
- Line 87: a redundant `simp` made no progress; the derivative identity proof was adjusted.
- Lines 158/169: function-iterate successor reductions did not normalize; added explicit function extensionality/simplification after the rewrite.
- Lines 204/207/255/256: the coordinatewise transformation was inferred with the wrong function type in downstream support-reduction code; remains a target for the next compiler result.
- Line 280: `Polynomial.exists_eval_ne_zero_of_natDegree_lt_card` was unavailable because `Mathlib.Algebra.Polynomial.Roots` was not imported; added the exact import.
- Lines 301/302: strong-induction alternative binder generated a hygienic name mismatch; remains to be corrected after the other elaboration errors are cleared.

The coefficient cast and natDegree orientation, polynomial derivative import, polynomial roots import, and iterate simplification were corrected in the new source. Some diagnostic sites remain unresolved; the source is not yet a passing Lean module.

## 43. R6 corrected-source submission

- Request: `ppsch-expalg-53e3a85-e01-r6`.
- Source commit: `53e3a859210ce4c8d594ade83299fe751000311f`.
- Request publication commit: `75122cf69f3bad3d4dc462ee84cf38e4fc2ceafe`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

Preflight confirmed the exact module remains registered in Lake and the induction theorem is present. The initial workflow lookup returned no run; execution is UNKNOWN. No polling/retry was performed.

R6 source was submitted for the next compiler diagnostics, but it should not be described as fixed/passing: the product-rule algebra, iteration reductions, coordinatewise iterate inference, and strong-induction pattern still need validation/correction.
## 44. R6 diagnostics and safe reduction

R6 (`ppsch-expalg-53e3a85-e01-r6`) failed native compilation with exit code 1. Confirmed errors:

- `expFrequencyStep_natDegree`: the constant-polynomial branch did not simplify the natDegree of a nonzero scalar multiple; the positive-degree branch used the left-addition theorem with the wrong summand orientation.
- `hasDerivAt_expFrequency`: the product-rule result was not normalized to the proposed expression; the `ring`/`simp` sequence left an unsolved goal.
- `iterate_expEliminationOperator_expPolynomial` and `iterate_top_frequency`: successor-iterate reductions remained unsolved.
- `expPolynomial_support_reduction` and `expPolynomial_relation_erases_max`: the local coordinatewise iterate function was inferred as a polynomial endomorphism instead of a function-family endomorphism, and max/erase argument order mismatches remained.
- `polynomial_ne_zero_has_nonzero_eval`: the referenced polynomial root theorem name was unavailable in the pinned API.
- strong induction: the alternative binder pattern did not match Lean's generated hygienic constructor name.

Rather than continue layering speculative patches over an extensively failing file, the source was safely reduced to the independent derivative core: coefficient transformation, top-frequency identity, polynomial-exponential derivative, and the one-frequency `(d/dw-m)` identity. The unverified finite-support induction and root-existence helpers were removed from the submitted module. `ExpPolynomialIndependence` remains an explicit Prop target, not a proved theorem.

## 45. R7 reduced-core submission

- Request: `ppsch-expalg-bb09436-e01-r7`.
- Source commit: `bb0943609c8c27e406ebe503064e4b82b7fc7cec`.
- Request publication commit: `9be5fb669596c356ffc55ca2dcbeff82c13191d8`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

Preflight confirmed the exact module remains registered in Lake and the submitted source contains no `sorry`, `admit`, or global `axiom`. Initial workflow lookup returned no associated run; execution is UNKNOWN.

R7 only checks the reduced derivative core. It does not check or prove finite-support induction, exponential-polynomial independence, or PP-B1. Those remain open and must be rebuilt incrementally after the derivative core compiles.
## 46. Exact R6 diagnosis — compiler failure, not runner failure

R6 completed its native build phase and failed with Lean exit code 1. The runner, source checkout, and target routing all worked. The failure is source elaboration.

Confirmed pinned Mathlib API corrections for the next iteration:

- The nonzero-evaluation lemma exists in `Mathlib/Algebra/Polynomial/Roots.lean` as `Polynomial.exists_eval_ne_zero_of_natDegree_lt_card`. The earlier import path used `Mathlib.RingTheory.Polynomial.Roots`, which was incorrect; the correct import is `Mathlib.Algebra.Polynomial.Roots`. Its final argument is the explicit bound `p.natDegree < #ℂ`, not merely a generic `simp` guess.
- `Polynomial.natDegree_add_eq_left_of_natDegree_lt h` expects the right summand to have smaller degree than the left. For `p.derivative + C(c)*p`, first rewrite with `add_comm` so the nonzero scalar multiple is the left summand and derivative is the right summand.
- The constant-polynomial case should use `natDegree_C_mul`/`natDegree_C` with `C_ne_zero`, or a direct `natDegree_mul` argument; `simp [hc]` did not normalize the natDegree of the product.
- The one-frequency product derivative should be normalized by `convert hp.mul he using 1 <;> simp only [mul_assoc, mul_comm, mul_left_comm]`, rather than asking `ring` to rewrite the `HasDerivAt` function arguments.
- The coordinatewise iterate must use the function-level equality `Function.iterate_succ_apply'` with explicit `change`/`funext`; the prior `congrArg` left the iteration composition unreduced.
- The strong-induction branch should use the actual constructor name generated by `Finset.strongInductionOn`; a safer alternative is `induction S using Finset.strongInductionOn with | @h S ih => ...` after checking the exact eliminator signature, or replace it with a custom cardinal strong induction on `S.card`.

These are targeted repair instructions from the native diagnostics and pinned-source inspection. They have not yet been applied to the full proof; R7 intentionally checks only the reduced derivative core.

## 47. R7 observation

Request `ppsch-expalg-bb09436-e01-r7` is bound to source `bb0943609c8c27e406ebe503064e4b82b7fc7cec`, request publication commit `9be5fb669596c356ffc55ca2dcbeff82c13191d8`, target `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`, worker `leaner-e-01`. The initial one-shot workflow lookup returned run `50184293818` with status `in_progress`.

No subsequent status polling is performed in this prelean pass. The reduced module should be judged from the request-bound native result when available.

## 48. Next prelean sequence

1. Obtain the R7 result before changing the reduced source, to isolate whether the one-frequency derivative core compiles.
2. If it passes, restore polynomial coefficient algebra and degree preservation in a separate module, using the corrected `Roots` import and exact natDegree lemmas.
3. Restore finite-sum and iterate lemmas as separate modules so each compiler request isolates one dependency layer.
4. Rebuild support reduction and strong induction only after those component modules pass.
5. Keep the pairwise analytic theorem and countable specialization conditional until the exponential-polynomial independence theorem is actually proved.

Status: PRELEAN IN PROGRESS. R6 failed on Lean elaboration; R7 is the reduced-core native check, last observed in progress. No closure signal.
## 49. R7 diagnostic and chain-rule correction

R7 (`ppsch-expalg-bb09436-e01-r7`) failed with exit code 1. Its reduced module isolated the remaining errors to the complex exponential chain-rule proof at lines 30–31: `ring` was being applied to goals generated by `convert` that included function equality, which is not an algebraic normalization problem.

**CORRECTION:** Replaced the composition proof with direct simplification of `HasDerivAt.comp` using `Function.comp_def`, and split the product-rule conversion into explicit function equality (`rfl`) and derivative algebra (`ring`). This avoids asking `ring` to solve a function-level goal.

## 50. R8 exact-source submission

- Request: `ppsch-expalg-acab4e5-e01-r8`.
- Source commit: `acab4e532006949c15fee3515bb7e42b45817440`.
- Request publication commit: `b394bca0d26c4dd7e25c6dfbd8a4cd2acfe10cf8`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

Preflight confirmed the source is the exact current revision and the Lake module registration remains present. Initial workflow lookup returned no run; execution is UNKNOWN.

R8 checks only the reduced derivative core. The finite-support exponential-polynomial theorem and PP-B1 remain open. No native pass or closure signal has been recorded.
## 51. R8 diagnosis and R9 correction

R8 failed with exit code 1. The exponential chain-rule subproof itself now elaborated and produced the expected derivative `he`. The remaining error was the product-rule `convert hp.mul he using 1`: Lean generated two goals, one function equality and one derivative-value equality. The previous `ring` was incorrectly applied to both.

**CORRECTION:** Split the goals explicitly:

  convert hp.mul he using 1
  · rfl
  · ring

This discharges function equality by reflexivity and uses commutative-ring normalization only for the derivative expression.

## 52. R9 submission

- Request: `ppsch-expalg-9a80ba4-e01-r9`.
- Source commit: `9a80ba44f7a79e68168e855d8ae0aab2f4d5c1f2`.
- Request publication commit: `ef3a48d7604d37668b5019c50113903fb2af071a`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

Preflight confirmed the exact module target is registered and the product-rule goals are split as intended. Initial workflow lookup returned no run; execution is UNKNOWN.

R9 tests the reduced derivative core only. It does not establish exponential-polynomial independence or PP-B1. No closure signal.
## 53. R9 diagnostic and R10 correction

R9 failed with exit code 1. The chain-rule derivative `he` was established. The remaining product-rule conversion generated a function-equality goal:

  (fun z => p.eval z * exp ((j:ℂ)*z)) = (fun z => p.eval z) * (fun z => exp ((j:ℂ)*z)).

This is pointwise function equality, not definitional equality at the function level. The previous `rfl` therefore failed.

**CORRECTION:** Prove the function equality extensionally:

  convert hp.mul he using 1
  · funext z
    rfl
  · ring

R10 exact-source request:
- Request: `ppsch-expalg-a267904-e01-r10`.
- Source commit: `a267904a0aeeb1bf51c93f72d1276b14915eecbb`.
- Request publication commit: `d4f31fdeb83f4e34d0cbea5085eb3d23c007fba1`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

Preflight confirms exact source and Lake module registration. Initial workflow lookup returned no run; execution is UNKNOWN.

R10 checks only the reduced derivative core. No native pass or PP-B1 closure is claimed.
## 54. R10 diagnosis and R11 correction

R10 failed at the product-rule conversion. The compiler clarified that the first goal after `convert hp.mul he using 1` was not the expected function equality but a typeclass instance equality (`Complex.addCommGroup = NormedField.toNormedCommRing.toAddCommGroup`). The `convert` tactic had introduced an unnecessary heterogeneous structure conversion, so adding `funext` was the wrong repair.

**CORRECTION:** Removed `convert` entirely. The product derivative is now proved by applying `HasDerivAt.mul` and normalizing the pointwise product and commutative-ring expression directly:

  simpa only [Pi.mul_apply, mul_assoc, mul_comm, mul_left_comm] using hp.mul he

This is the appropriate proof shape: no typeclass equality subgoal and no manual function extensionality.

## 55. R11 submission

- Request: `ppsch-expalg-69a3835-e01-r11`.
- Source commit: `69a383567061c750eaa9e23f4fe3fb1f8c423135`.
- Request publication commit: `1dd457a6dd4d686f5d2569ea1c8e1fb53c6a5799`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

Preflight confirmed the exact-source proof expression and Lake registration. Initial workflow lookup returned no associated run; execution is UNKNOWN.

R11 checks the reduced derivative core only. No native pass or bridge closure is claimed.
## 56. R11 diagnosis and R12 product-orientation correction

R11 failed with a precise mismatch: `HasDerivAt.mul hp he` elaborated to the product function `exp * eval`, not `eval * exp`, and its derivative was represented as `exp * p' + j * (exp * p)`. The prior target used the opposite pointwise function order and a differently factored derivative. This was not a compiler or CI infrastructure failure.

**CORRECTION:** Aligned the theorem's function and derivative targets with the actual `HasDerivAt.mul` result: use `exp ((j:ℂ)*z) * p.eval z` and derivative `exp ((j:ℂ)*w) * (p'.eval w + j*p.eval w)`. The downstream `deriv_expFrequency` statement now uses the same product orientation. This removes the unnecessary heterogeneous function conversion.

## 57. R12 submission

- Request: `ppsch-expalg-077964d-e01-r12`.
- Source commit: `077964d967024d552a6f6ddac9522c75183bbc25`.
- Request publication commit: `b7b6b278ebf2c484fc6e6b7989c8c3e0f7798692`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

Preflight confirms exact source and Lake module registration. Initial workflow lookup returned no associated run; execution is UNKNOWN.

R12 tests the reduced derivative core only. No native pass or PP-B1 closure is claimed.
## 58. R12 product-rule diagnosis and R13 derivative rewrite

R12 failed because the `HasDerivAt.mul` result carried a different inferred normed-field/additive-structure instance from the target. Reordering the product did not resolve that instance mismatch. The same result also showed the derivative expression factorization differs: `exp*p' + j*(exp*p)` versus `exp*(p'+j*p)`.

**CORRECTION:** Removed the `HasDerivAt.mul` route entirely. `ExpPolynomialAlgebra.lean` now proves the base derivative using `deriv_mul` with explicit `DifferentiableAt` hypotheses for polynomial evaluation and the exponential. The elimination identity is derived from that pointwise derivative formula. This avoids the coercion-sensitive derivative structure mismatch.

New declarations: `deriv_expFrequency_base` and rebuilt `deriv_expFrequency`.

## 59. R13 submission

- Request: `ppsch-expalg-b007615-e01-r13`.
- Source commit: `b00761513fe8dd9438b269927b49b03c819e3ddc`.
- Request publication commit: `9695de88b97c5bac0a489283c67ce6634ecda502`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

Preflight confirmed the exact module target and both derivative declarations. Initial workflow lookup returned no run; execution is UNKNOWN.

R13 checks only the derivative core. No native pass or PP-B1 closure is claimed.
## 60. R13 observation and R14 source correction

R13 (`ppsch-expalg-b007615-e01-r13`) was last observed in progress. It tests the `deriv_mul` base derivative declaration.

Static source review then found a downstream stale reference: `deriv_expFrequency` still invoked the removed `hasDerivAt_expFrequency` theorem. This was an internal source dependency error introduced during the switch from `HasDerivAt.mul` to `deriv_mul`.

**CORRECTION:** Rewrote `deriv_expFrequency` to invoke `deriv_expFrequency_base` directly, then normalize the coefficient expression. This makes the dependency chain explicit and removes the stale reference.

## 61. R14 submission

- Request: `ppsch-expalg-f28f805-e01-r14`.
- Source commit: `f28f805379e74ee0f6671f0480fa92729b804515`.
- Request publication commit: `b3d89a37cf46c26be996f7b764f859a59b1896f4`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

Preflight confirmed the exact module remains registered and the downstream theorem now uses `deriv_expFrequency_base`. Initial workflow lookup returned no run; execution is UNKNOWN.

R14 checks the reduced derivative core with the stale dependency removed. It does not yet include or verify finite-support exponential-polynomial independence.
## 62. R14 observation and next coefficient layer

R14 (`ppsch-expalg-f28f805-e01-r14`) is bound to source `f28f805379e74ee0f6671f0480fa92729b804515`, request publication commit `b3d89a37cf46c26be996f7b764f859a59b1896f4`, and was observed `in_progress` in workflow run `50186521551` at the last lookup. It checks the derivative core before the next layer is restored.

## 63. Isolated coefficient-degree layer

Created `ExpPolynomialCoefficients.lean` with the following declarations:

- `natDegree_C_mul_of_ne_zero`: nonzero scalar multiplication preserves polynomial natDegree, via `Polynomial.natDegree_C_mul_of_isUnit`.
- `expFrequencyStep_natDegree`: for j<m, the coefficient transform p' + C(j-m)*p preserves natDegree.
- `expFrequencyStep_ne_zero`: derives nonvanishing from degree preservation.

Registered the module in an opt-in `PairExpCoefficientCheck` Lake library. It imports the derivative core, so the scoped native build checks both dependency layers without modifying the default target.

## 64. Coefficient-layer native request

- Request: `ppsch-coeff-23d3554-e01-r1`.
- Source commit: `23d3554560a127121bb9f93a2c2ef5ea7bb1bde3`.
- Request publication commit: `6c359c8fe6ff1f2bdf5cd66f4dfd13d4b9e800bd`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialCoefficients:leanArts`.
- Worker: `leaner-e-01`.

Preflight confirms exact module and Lake registration. Initial workflow lookup returned no run; execution is UNKNOWN.

Current state: R14 derivative-core request and coefficient-layer request are separate immutable submissions. Neither has a recorded pass at this point. Do not issue `!=!`.
## 65. Finite-sum request diagnostic

The coefficient-layer request `ppsch-coeff-23d3554-e01-r1` failed before reaching its own declarations because its imported `ExpPolynomialAlgebra` dependency failed. The compiler's exact error at `ExpPolynomialAlgebra.lean:25` was that `rw [deriv_mul]` could not find a syntactic product function: the target was written as a lambda `fun z => p.eval z * exp ...`, whereas the theorem expects a product of functions.

**CORRECTION:** Added an explicit `change` exposing the lambda as `(fun z => p.eval z) * (fun z => exp ...)` before rewriting with `deriv_mul`. This is a syntactic elaboration correction; the coefficient-degree lemmas themselves have not yet been reached by native compilation.

## 66. R15 derivative-core submission

- Request: `ppsch-expalg-fbf592d-e01-r15`.
- Source commit: `fbf592df1088835403252167d657757d48df5a32`.
- Request publication commit: `3d435dd665334bf831076e4d08cc95f3ee7d3fb5`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

Preflight confirmed the exact module registration and the explicit product-form change. The request has been published; no associated workflow run has yet been observed. Execution is UNKNOWN.

R15 isolates the corrected derivative dependency. The finite-sum and coefficient modules remain unverified. No bridge closure signal.
## 67. R15 native diagnostics

R15 (`ppsch-expalg-fbf592d-e01-r15`) failed at the reduced derivative core. The diagnostics identify two issues:

- `rw [deriv_mul]` did not match because the target was a lambda whose body contained a product; the product had to be exposed as a product of functions using `change`.
- `Polynomial.differentiableAt_eval` is not present in the pinned Mathlib API. The polynomial evaluation differentiability proof must use `fun_prop` or the derivative provider `Polynomial.hasDerivAt`.

The attempted explicit `change` was applied after R15's source commit and is not included in its diagnostics. The current source now uses `change` before `rw [deriv_mul]`, explicit `fun_prop` differentiability goals, and the exact derivative identities `(p.hasDerivAt w).deriv` and `he.deriv`.

## 68. R16 corrected derivative-core request

- Request: `ppsch-expalg-2496133-e01-r16`.
- Source commit: `24961332aa0db73130716378a7f2585f85a83b55`.
- Request publication commit: `554d2835938d86b272bfd83a56acd9040bc7a2c1`.
- Package: `Irrationality-operator`.
- Target: `+PARTIAL_PARTIAL_SCHANUEL.ExpPolynomialAlgebra:leanArts`.
- Worker: `leaner-e-01`.

R16 includes the corrected product-function form and explicit polynomial/exponential derivative identities. Preflight confirmed the exact module remains registered. Initial workflow lookup is not yet available; execution is UNKNOWN.

## 69. Finite-sum layer prelean correction

`ExpPolynomialFiniteSum.lean` has also been revised to expose each summand as a product of functions before applying `deriv_mul`, using `Finset.sum_congr` rather than the earlier `congr 1; ext` pattern. This is static preparation only; it is not admitted separately because it imports the derivative module, whose R16 check is still pending.

Current state: PRELEAN IN PROGRESS. R15 failed; R16 is the corrected derivative-core request. Coefficient and finite-sum layers remain unverified. No closure signal.