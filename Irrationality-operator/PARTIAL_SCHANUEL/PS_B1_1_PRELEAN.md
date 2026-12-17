# PS-B1.1 — meromorphic differential field (prelean)

Status: PRELEAN IN PROGRESS; no bridge closure signal.  
Target: PARTIAL_SCHANUEL.  
Toolchain target: pinned Lean 4.33.0 / NativeMathlib433.  
Execution boundary: static preparation only; no local Lean/Lake/kernel execution.

## 1. Objective

Construct a characteristic-zero differential field K containing the selected branch functions f_k and their exponentials, with derivation D satisfying

  D(f_k) = d f_k / ds,
  D(exp(f_k)) = D(f_k) * exp(f_k).

This bridge only constructs the differential-field setting. The constant-field identification and rational independence are PS-B1.2, not silently included here.

## 2. CORRECTION — use the holomorphic-function fraction field on the actual domain

Do not construct a second analytic-tail germ ring unless the direct route fails. The clean candidate is:

  D_rho = {z : C | 1 < z.re + rho * log rho},
  H_rho = {f : C -> C | AnalyticOnNhd C f D_rho},
  K_rho = FractionRing(H_rho).

Here H_rho is the commutative ring of holomorphic functions on the connected half-plane D_rho. It is an integral domain by the identity theorem. Its fraction field is the meromorphic function field on D_rho in the usual analytic sense.

The exact field construction is deliberately phrased as a fraction field of holomorphic functions. This avoids dependence on `Mathlib.Analysis.Meromorphic.FunctionField`, which is present in newer Mathlib snapshots but is absent from the pinned Mathlib 4.33 source revision `db584cd6d46c92f209a44c0f1c829460d327499d`.

## 3. Pinned Mathlib facts inspected

The following declarations were checked against the pinned Mathlib 4.33 source revision:

- `AnalyticOnNhd` and analytic uniqueness infrastructure are available through the analytic modules.
- `AnalyticOnNhd.fderiv_of_isOpen` is the candidate closure theorem for derivatives on an open domain; specialize to complex one-dimensional `deriv`.
- `Mathlib.Analysis.Meromorphic.IsolatedZeros` contains `MeromorphicOn.deriv_eventuallyEq_codiscreteWithin` and the meromorphic identity-principle infrastructure.
- `Mathlib.RingTheory.Derivation.Basic` contains `Derivation` and `Derivation.mk'`.
- `Mathlib.Analysis.Meromorphic.FunctionField` is NOT present at the pinned revision; do not import it or rely on its `MeromorphicOn.functionRing` API.

## 4. Source construction layers

### PS-B1.1a — domain geometry

Define D_rho as the strict real half-space `z.re > 1 - rho * log rho`. Prove:

1. D_rho is convex using the real-part half-space convexity lemma.
2. D_rho is therefore preconnected via `Convex.isPreconnected`.
3. D_rho is nontrivial by exhibiting two distinct real points above its boundary.
4. D_rho is open, as the preimage of an open real interval under `Complex.re`.

### PS-B1.1b — holomorphic function ring

Define H_rho as the subtype of functions analytic on a neighborhood of every point of D_rho.

Give H_rho its pointwise commutative-ring and C-algebra structures by subtype inheritance. Prove the carrier is closed under 0, 1, addition, negation, multiplication and constant functions using the corresponding `AnalyticOnNhd` closure lemmas.

### PS-B1.1c — integral-domain proof

Suppose f*g=0 in H_rho. If f is not the zero function, choose z₀ in D_rho with f(z₀)≠0. Continuity gives a neighborhood on which f is nonzero; therefore g vanishes on that neighborhood. Analytic uniqueness on the preconnected domain D_rho forces g=0 on D_rho. Thus H_rho has no zero divisors.

Careful: the proof uses the global function equality and analytic uniqueness; it must not infer pointwise nonvanishing everywhere from f≠0.

### PS-B1.1d — fraction field

Use Mathlib's `FractionRing` / `IsFractionRing` construction for the integral domain H_rho. Establish the canonical algebra map H_rho -> K_rho is injective and that K_rho is a field of characteristic zero.

### PS-B1.1e — derivation on H_rho

Define δ_H(f) as the pointwise complex derivative `deriv f`. Use `AnalyticOnNhd.fderiv_of_isOpen` (or its exact pinned equivalent) to show δ_H(f) remains in H_rho.

Prove δ_H is C-linear and satisfies the Leibniz rule using `deriv_add`, `deriv_const`, `deriv_mul`, and the corresponding scalar derivative identities. Package it as `Derivation ℂ H_rho H_rho` using `Derivation.mk'` after constructing its underlying linear map.

### PS-B1.1f — extend to the fraction field

Define on fractions by the quotient rule:

  δ_K(a / b) = (δ_H(a) * b - a * δ_H(b)) / b^2,  b ≠ 0.

Prove this is independent of the chosen numerator/denominator representation, is C-linear, and satisfies Leibniz. Prefer an existing pinned Mathlib derivation-localization extension if one is found; otherwise prove the quotient-rule extension directly from `IsFractionRing` representation lemmas.

Do not use a choice of numerator/denominator without proving representative independence.

## 5. Embedding the FDSP₂ branch functions

For each k, the source already supplies the analytic branch function `branchFunction ... k`. Prove it belongs to H_rho by the Dirichlet-series holomorphy theorem on D_rho. Then map it into K_rho through the fraction-field algebra map.

Likewise, `Complex.exp ∘ branchFunction` belongs to H_rho by analytic composition. Verify in K_rho that

  δ_K (exp(f_k)) = δ_K(f_k) * exp(f_k).

This identity is the differential exponential equation required by the later Ax bridge.

## 6. Important dependency boundary

PS-B1.1 does NOT prove that the constant field of K_rho is exactly C. That is PS-B1.2. The proof of `Const(K_rho)=C` is a separate theorem about zero derivative in the fraction field and must account for denominator zeros.

PS-B1.1 also does not apply Ax. The exact Ax theorem and rank hypothesis belong to PS-B1.3.

## 7. Prelean checks before CI admission

1. Confirm every import and declaration exists in the exact pinned Mathlib 4.33 snapshot.
2. Confirm the half-space geometry lemmas and their arguments.
3. Confirm the `AnalyticOnNhd` derivative closure theorem's exact signature.
4. Confirm the `FractionRing` construction and representation lemmas.
5. Confirm `Derivation.mk'`'s exact signature.
6. Write the fraction-representative-independence proof before admitting the derivation source to CI.
7. Ensure no `sorry`, `admit`, or unapproved axiom is introduced.

## 8. Evidence state

- Mathematical construction route: identified.
- New Lean source: not yet written.
- Static API compatibility: partially checked; exact signatures still need inspection against pinned source.
- CI admission: not submitted.
- Native compilation: not run.
- PS-B1.1 closure: OPEN.
- `!=!` signal: NOT ISSUED.
## 9. Second route inspection — codiscrete meromorphic germs

Further inspection of the exact pinned Mathlib 4.33 source shows that the derivative can be made well-defined on codiscrete meromorphic germs directly:

- `Mathlib.Analysis.Meromorphic.IsolatedZeros` contains `MeromorphicOn.deriv_eventuallyEq_codiscreteWithin` at the pinned revision.
- The same file provides the local meromorphic identity principle `MeromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin`.
- `Mathlib.RingTheory.Derivation.Basic` provides `Derivation.mk'`.
- The newer `Mathlib.Analysis.Meromorphic.FunctionField` module is absent at the pinned revision.

This suggests a shorter alternative to the fraction-field quotient-rule extension:

1. Define `M_rho := {f : C -> C // MeromorphicOn f D_rho}` with the pointwise subalgebra structure over C.
2. Map `M_rho` into `Germ (codiscreteWithin D_rho) C` using `Germ.coeAlgHom`; define K_rho as the range subalgebra.
3. Prove K_rho is a field by the meromorphic identity theorem: a nonzero codiscrete germ has a representative not eventually zero; on a preconnected domain, `f * f⁻¹` agrees with 1 on a codiscrete subset. This is the proof that the newer FunctionField module packages as `MeromorphicOn.mul_inv_eventuallyEq`.
4. Define D on the image by sending the germ of f to the germ of `deriv f`. Well-definedness is exactly `MeromorphicOn.deriv_eventuallyEq_codiscreteWithin`.
5. Prove D is C-linear and Leibniz using `deriv_add`, `deriv_const_smul`, and `deriv_mul`, then package with `Derivation.mk'`.

This route avoids the fraction-field quotient-rule representative problem. It still requires a local proof of the field inverse identity and a careful construction of the range subalgebra and induced derivative.

## 10. Revised preferred implementation

Prefer the codiscrete meromorphic germ construction if its local field proof is manageable. It makes the derivation descend directly and uses an exact pinned theorem for derivative congruence. Keep the holomorphic fraction-field construction as fallback.

Do not mark PS-B1.1 closed merely because the data type is a field: the derivation, its well-definedness, C-linearity, and Leibniz law are all part of this bridge.

Current state remains PRELEAN. No Lean source or CI request has been submitted, and no `!=!` signal is issued.
## 11. Exact pinned zero-set lemma located

At the pinned Mathlib 4.33 revision, `Mathlib.Analysis.Meromorphic.IsolatedZeros` contains:

  MeromorphicOn.codiscreteWithin_setOfPred_ne_zero

with hypotheses:

  h₁f : MeromorphicOn f U
  h₂f : ∀ u ∈ U, meromorphicOrderAt f u ≠ ⊤

and conclusion:

  ∀ᶠ x in codiscreteWithin U, f x ≠ 0.

This is the exact nonvanishing-on-a-codiscrete-set lemma needed for the field inverse proof. The remaining step is to derive `h₂f` from nonzero function-ring germ using the meromorphic identity principle on the preconnected domain. Thus the local field proof is now reduced to a specific identity-principle lemma, not a generic isolated-zero argument.

The same pinned file also confirms `MeromorphicOn.deriv_eventuallyEq_codiscreteWithin`, so the derivative descends to the codiscrete germ quotient without a fraction-rule representative-independence proof.

## 12. Revised bridge decomposition

- PS-B1.1a: prove D_rho is open, convex/preconnected, and nontrivial.
- PS-B1.1b: construct the meromorphic-function subalgebra and its map into `Germ (codiscreteWithin D_rho) ℂ`.
- PS-B1.1c: show a nonzero germ has no point of local identically-zero order; use the meromorphic identity principle.
- PS-B1.1d: use `codiscreteWithin_setOfPred_ne_zero` to prove the representative is nonzero codiscretely, then prove the image subalgebra is a field.
- PS-B1.1e: descend derivative using `deriv_eventuallyEq_codiscreteWithin`.
- PS-B1.1f: prove C-linearity and Leibniz on the quotient and package as `Derivation ℂ Kρ Kρ`.
- PS-B1.1g: embed each FDSP₂ branch function and exponential in Kρ and verify the exponential differential equation.

Prelean remains in progress. No source has been submitted to CI. No bridge closure signal.
## 13. Pinned-API resolution: construct the field as a meromorphic germ subalgebra

The pinned 4.33 source has `Mathlib.Order.Filter.Germ.Basic` (not the newer `Germ.Algebra` file). It supplies:

- `Germ` as a quotient by `EventuallyEq`;
- `Germ.coe_eq` characterizing equality of function germs;
- `Germ.lift` / quotient lifting;
- `Germ.coeRingHom` and the commutative-ring structure on germs;
- `Module R (Germ l M)` for pointwise scalar multiplication.

`Algebra.ofModule` is available in the pinned algebra API. Therefore the scalar algebra structure on germs can be built from the pointwise C-module action, the germ-ring multiplication, and the commuting/scalar-tower identities. Do not rely on the newer `Germ.coeAlgHom` declaration.

### 13.1 Domain

Let `cρ := 1 - rho * Real.log rho` and

  Dρ := {z : ℂ | cρ < z.re}.

Then:

- `isOpen` follows as the preimage of `Set.Ioi cρ` under `Complex.re`;
- `Convex ℝ Dρ` follows from `convex_halfSpace_re_gt cρ`;
- `IsPreconnected Dρ` follows from `Convex.isPreconnected`;
- `Dρ.Nontrivial` follows by choosing two distinct real numbers strictly greater than cρ.

Relate this set to the existing `branchDomain rho` by unfolding both definitions and `sub_lt_iff_lt_add`/`linarith`.

### 13.2 Meromorphic germ subalgebra

Set `lρ := Filter.codiscreteWithin Dρ` and `Gρ := Filter.Germ lρ ℂ`.

Define the candidate subalgebra Kρ of Gρ by its carrier:

  γ ∈ Kρ ↔ ∃ f : ℂ → ℂ, MeromorphicOn f Dρ ∧ (f : Gρ) = γ.

Construct the subalgebra operations from `MeromorphicOn.zero`, `.one`, `.add`, `.mul`, and constant meromorphic functions. The C-algebra map is the germ of constant functions. The pointwise C-module structure on Gρ and `Algebra.ofModule` supply the ambient algebra structure; verify the scalar tower and smul multiplication identity explicitly.

### 13.3 Field inverse

Take γ∈Kρ with γ≠0 and choose a meromorphic representative f with germ f=γ.

1. From γ≠0 and `Germ.coe_eq`, derive `¬ f =ᶠ[lρ] 0`.
2. Prove `∀ z∈Dρ, meromorphicOrderAt f z ≠ ⊤`. If the order were ⊤ at some z, the meromorphic normal-form theorem gives f=0 on a punctured neighborhood of z; because Dρ is open, choose the neighborhood inside Dρ. The analytic/meromorphic identity principle on preconnected Dρ then gives f=0 codiscretely on Dρ, contradiction.
3. Apply the pinned theorem `MeromorphicOn.codiscreteWithin_setOfPred_ne_zero` to get `∀ᶠ z in lρ, f z ≠ 0`.
4. `MeromorphicOn.inv` gives a meromorphic representative f⁻¹. Pointwise `f*f⁻¹=1` on the eventual nonzero set, so `Germ.coe_eq` proves γ * germ(f⁻¹)=1.
5. This proves the nonzero elements of Kρ are invertible. Install the field structure by the exact `Field`/`IsField` constructor available in pinned Lean 4.33; do not assume an ambient field instance on all germs.

### 13.4 Derivation descends to Kρ

Define on representatives

  Dρ(germ(f)) := germ(deriv f).

Well-definedness is exactly the pinned theorem:

  MeromorphicOn.deriv_eventuallyEq_codiscreteWithin

applied to two meromorphic representatives agreeing on `lρ`. The target belongs to Kρ because `MeromorphicOn.deriv` proves the derivative remains meromorphic.

Use `Germ.lift` (or its underlying quotient lift) to define the map on all germs, then restrict/codRestrict to Kρ. Prove:

- additivity from `deriv_add` on the codiscrete set where representatives are differentiable;
- C-linearity from `deriv_const_smul`;
- Leibniz from `deriv_mul` on the codiscrete set where the meromorphic representatives are analytic/differentiable.

Then package the resulting C-linear map as `Derivation.mk'` using its Leibniz rule. The derivative of the constant function is zero, as required by the derivation structure.

### 13.5 Branch and exponential elements

Show each `branchFunction ... k` is analytic, hence meromorphic, on Dρ using the FDSP₂ Dirichlet-series convergence theorem already used to define its right-half-plane germ. Its exponential is analytic by analytic composition. Map both representatives into Kρ. The identity

  deriv (fun z => Complex.exp (f z)) = (deriv f) * (fun z => Complex.exp (f z))

holds on Dρ by `HasDerivAt.cexp` / the analytic chain rule and yields the differential exponential equation in Kρ.

## 14. Exact scope and outstanding checks

This design now avoids both unsupported shortcuts:

- no import of the post-4.33 `Mathlib.Analysis.Meromorphic.FunctionField`;
- no quotient-rule extension through a separately constructed fraction field.

Still to check in exact source before writing the Lean module:

1. exact signatures of `Germ.lift`, `Germ.coe_eq`, and the pointwise Module instance in `Germ.Basic`;
2. exact `Algebra.ofModule` arguments and scalar-tower instances;
3. the meromorphic identity-principle theorem needed in step 13.3.2, including its open-domain neighborhood argument;
4. exact names of `MeromorphicOn.zero`, `.one`, `.add`, `.mul`, `.inv`, and `.deriv` in the pinned source;
5. exact differentiability hypotheses for `deriv_add` and `deriv_mul` and the filter proof that meromorphic functions are analytic/differentiable codiscretely.

PS-B1.1 remains PRELEAN, not closed. No source module has yet been admitted to CI, and no `!=!` signal is issued.
## 15. Exact connected-domain order lemma — direct field proof

Further inspection of the pinned `Mathlib.Analysis.Meromorphic.Order` source located the precise theorem:

  MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected

Its hypotheses are a meromorphic function on U, a proof `IsPreconnected U`, two points x,y∈U, and finite order at x; it concludes finite order at y. The same pinned file also contains:

  MeromorphicOn.isClopen_setOfPred_meromorphicOrderAt_eq_top
  MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall

These are sufficient for the field inverse proof. The correct argument is:

1. If the germ of f is nonzero, not every point of U can have order ⊤. Otherwise `meromorphicOrderAt_eq_top_iff` gives a punctured neighborhood of zero at every point. Since U is open, this says f=0 along `codiscreteWithin U`, contradicting the nonzero germ.
2. Therefore choose x∈U with `meromorphicOrderAt f x ≠ ⊤`.
3. Apply `meromorphicOrderAt_ne_top_of_isPreconnected` to propagate finite order to every y∈U.
4. Apply `MeromorphicOn.codiscreteWithin_setOfPred_ne_zero` to obtain eventual nonvanishing.
5. The reciprocal is meromorphic by `MeromorphicOn.inv`, and multiplication by the reciprocal is 1 on that eventual nonzero set. Thus the germ is invertible.

This removes the previously described need to prove a general meromorphic identity theorem from scratch. It also avoids confusing the newer `FunctionRing` implementation with what exists in the pinned 4.33 source.

### Exact correction to API names

The pinned source's propagation theorem is named `MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected` (not `MeromorphicOn.order_ne_top_of_isPreconnected`). The `exists_order_ne_top_iff_forall` spelling mentioned in newer `Divisor.lean` documentation is not the declaration name in this pinned source; use the actual `meromorphicOrderAt` names above.

PS-B1.1 remains PRELEAN: the mathematical field inverse argument is now reduced to existing pinned lemmas, but the concrete `Kρ` subtype/subalgebra, its field instance, and the descended derivation still need Lean source and native CI verification.

## 16. Source implementation and CI admission

The pinned-4.33 field construction has now been written in two modules:

- `GermAlgebraBackport.lean` — local germ-algebra compatibility layer.
- `MeromorphicFunctionField.lean` — codiscrete meromorphic function ring and field instance.

A descended derivation candidate is written in `DifferentialField_uncompiled.lean`. It chooses meromorphic representatives, defines the derivative germ, and attempts to prove representative independence, C-linearity and Leibniz using `MeromorphicOn.deriv_eventuallyEq_codiscreteWithin`, `MeromorphicOn.analyticAt_mem_codiscreteWithin`, `deriv_add`, `deriv_const_smul`, and `deriv_mul`.

Two immutable native CI requests have been published:

1. `partial-schanuel-b11-field-26eef74-e01-r1`, source `26eef746e9ff15b4b2d2820493c8363edbb1445f`, target `+PARTIAL_SCHANUEL.MeromorphicFunctionField:leanArts`.
2. `partial-schanuel-b11-deriv-cdb1c28-e01-r1`, source `cdb1c28c38d6b7eabb3ac6f54d7837e34b9b37bd`, target `+PARTIAL_SCHANUEL.DifferentialField_uncompiled:leanArts`.

At the time of this note, no request-bound workflow result has been observed. Both states remain UNKNOWN, not queued/pass/fail. No local Lean execution was performed. PS-B1.1 remains OPEN and `!=!` has not been issued.

## 17. CORRECTION — exact connected-domain order theorem

The earlier note in §15 named `MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected`. That declaration is NOT present in the pinned 4.33 source and must not be used.

The exact pinned theorem is:

  MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem

with signature:

  (hf : MeromorphicOn f U) (hU : IsConnected U) :
    (∃ u ∈ U, meromorphicOrderAt f u ≠ ⊤) ↔
    (∀ u ∈ U, meromorphicOrderAt f u ≠ ⊤).

This is exactly the required propagation statement, and it is proved from the clopen theorem `MeromorphicOn.isClopen_setOfPred_meromorphicOrderAt_eq_top` plus connectedness.

The field inverse proof is corrected accordingly: nonzero germ gives existence of one finite-order point (otherwise the representative is zero codiscretely); `exists_meromorphicOrderAt_ne_top_iff_forall_mem` then gives finite order everywhere; `codiscreteWithin_setOfPred_ne_zero` gives eventual nonvanishing; the reciprocal gives the inverse.

`MeromorphicFunctionField.lean` now requires `Fact (IsConnected U)` rather than only `Fact (IsPreconnected U)` for its field instance. The branch half-plane is convex and nonempty, hence connected.

PS-B1.1 remains OPEN. This correction supersedes the false theorem name in §15; no `!=!` signal.
## 18. FDSP₂ branch holomorphy on the actual half-plane

The branch-function inclusion into Kρ can be proved from the existing FDSP₂ `Mixed.lean` results; no new convergence theorem is needed.

For a branch jet j=(h,lambda,0,0), put

  a_j := twistedCoeff untwisted (weightFunction b c.val) h lambda 0 0.

`weight_entire hb c.property` gives differentiability of `weightFunction b c.val`. The existing theorem `mixed_summable` shows `LSeriesSummable a_j (y:ℂ)` for every real y with 1 < (y+h).re. Since h=branchShift rho k has h.re=rho*log rho, this holds for every y>1-rho*log rho. Therefore

  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable

gives `abscissaOfAbsConv a_j ≤ 1-rho*log rho`.

Then `LSeries_analyticOnNhd a_j` gives analyticity on its absolute-convergence half-plane. Compose with translation s↦s+h; `branchDomain rho` maps into that half-plane because

  1 < s.re + rho*log rho = (s+h).re.

Finally, `mixed_eval` identifies the translated L-series with `branchFunction` pointwise on `branchDomain rho`. Hence `branchFunction` is analytic on the entire domain Dρ and belongs to Kρ. Its exponential is analytic by composition with `Complex.exp`, hence also belongs to Kρ.

This closes the remaining representation input of PS-B1.1 at the paper/API level. The exact Lean source still needs to be added and checked in CI.