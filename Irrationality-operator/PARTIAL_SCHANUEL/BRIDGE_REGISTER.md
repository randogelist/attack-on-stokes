# NOTICE — optional restricted endpoint

This register tracks only the stronger FDSP₂-restricted PARTIAL_SCHANUEL theorem.
Its six historical bridges and immutable worker evidence are retained for audit.
They are not the acceptance checklist for universal classical SCHANUEL.

Canonical universal target and B-Tier register:
- ../SCHANUEL/README.md
- ../SCHANUEL/SCHANUEL_B-TIER.txt

No historical status, request binding, or evidence level is changed by this notice.

# PARTIAL_SCHANUEL — frozen bridge register

Branch: main  
Target: PARTIAL_SCHANUEL  
Status: six-bridge closure plan frozen  
Parent input: FDSP2_HYPERTRANSCENDENCE_GERMS  
Successful conditional-source build: Leaner-01, run #1657, exit code 0

## Frozen endpoint

Fix b >= 2, sigma, an admissible FrontdoorCode c, rho>0 and lambda>0. Set

  h_k = rho(log rho + 2 pi i k),
  f_k(s) = F_{A_c}(s+h_k,lambda),
  D_rho = {s in C : 1 < Re(s)+rho log rho},
  z_k = f_k(s_0).

Target: there is a countable E subset D_rho such that for every s_0 in D_rho  E:

1. (z_k) is Q-linearly independent;
2. for every nonempty finite I subset N,

     trdeg_Q Q(z_k, exp(z_k) : k in I) >= |I|+1;

3. trdeg_Q Q(z_k, exp(z_k) : k in N) = aleph_0.

This is restricted to the FDSP₂-generated branch family. It is not the universal Schanuel conjecture.

## Six frozen bridges

| ID | Frozen bridge | Required closure output | Current status |
|---|---|---|---|
| PS-B1.1 | Meromorphic differential field | Construct K=Mer(D_rho), derivation d/ds, characteristic zero, and verify the relevant exponential elements belong to K. | OPEN |
| PS-B1.2 | Constants and rational independence | Prove Const(K)=C and the selected f_k are Q-linearly independent modulo C. | OPEN |
| PS-B1.3 | Ax inequality | Authenticate exact Ax theorem/rank term; apply it to every nonempty finite branch family; select |I|+1 algebraically independent elements from {f_k,exp(f_k)}. | OPEN |
| PS-B2.1 | Discrete-zero-set theorem | Prove a nonzero holomorphic function on connected D_rho has a discrete, countable zero set; formalize countability of rational polynomial tests. | OPEN |
| PS-B2.2 | Countable exceptional set | Assemble one E for all finite I, polynomial tests and nonzero rational linear combinations; prove Countable E and E subset D_rho. | OPEN |
| PS-B3 | Exact transcendence-degree equality | Prove countable-generation upper bound and unbounded finite-rank lower bound yield trdeg_Q L=aleph_0. | OPEN |

These six are the complete closure checklist for the frozen endpoint. No seventh bridge is required unless a proof exposes a missing hypothesis or a counterexample.

## Parent and existing compiled source

`Core_uncompiled.lean`, `AxBridge_uncompiled.lean`, `Specialization_uncompiled.lean`, and `Main_uncompiled.lean` all compiled in the successful native build:

- Request: `partial-schanuel-ax01-ba8caec-e01-r6`
- Worker: `leaner-e-01`
- Run: `https://github.com/randogelist/test/actions/runs/50167015894`
- Native job exit: 0

This build proves that the conditional interfaces and their assembly elaborate. It does not discharge the provider assumptions and does not close any of the six mathematical bridges.

## Work protocol for each bridge

Use one of two source-preparation routes, selected according to the bridge:

### Route A — PRELEAN first

1. Inspect the exact parent declarations, relevant Mathlib APIs and dependencies.
2. Write the on-paper derivation and list every hypothesis.
3. Prepare the Lean source statically; do not run Lean locally.
4. Check imports, namespaces, signatures, theorem dependencies, and absence of `sorry`, `admit`, or unapproved axioms.
5. Submit the scoped target to the authorized native E worker through the pinned CI workflow.
6. Read the exact request-bound finished result and diagnostics.
7. If CI fails, repair the reported source issue and submit a new immutable request. Do not treat a source edit as a verified result.

### Route B — direct CI admission

Use only when the bridge's mathematical derivation, exact interfaces and source are already sufficiently settled. Submit the scoped source directly to the authorized native E worker. If CI fails, return to Route A for static diagnosis and repair.

CI is the native compilation/check route. No local Lean/Lake/kernel execution is permitted.

## Closure and signal rule

A bridge is CLOSED only when all of the following hold:

1. Its on-paper derivation is complete, with every hypothesis and dependency explicit.
2. Its Lean implementation proves the bridge theorem without an unapproved axiom, `sorry`, or `admit`.
3. The exact bridge target finishes on the authorized native E worker with exit code zero and request-bound diagnostics.
4. Every subbridge is closed.
5. The parent bridge theorem is included in the successful Lean-checked dependency chain.

Only then emit the exact signal:

  !=!

Emit `!=!` once per bridge, with its bridge ID and matching evidence. A successful build of a conditional provider interface is not a bridge closure signal. A parent target's exit code zero is not sufficient if it merely accepts the provider as an argument.

After all six bridges are closed, the PARTIAL_SCHANUEL capstone must be rebuilt against the closed providers and checked on the native worker. Only then may the target be marked A-Tier. A-Tierability readiness and successful conditional compilation are not A-Tier verification.

## Current evidence state

- Conditional source build: PASS (run #1657, exit code 0).
- PS-B1.1: OPEN.
- PS-B1.2: OPEN.
- PS-B1.3: OPEN.
- PS-B2.1: OPEN.
- PS-B2.2: OPEN.
- PS-B3: OPEN.
- `!=!` signals issued: none.
- Conditional-formal-closure signal: not issued.
- Final certification: not issued.

## Active bridge: PS-B1.1

Prelean work has started. The concrete route is documented in [PS_B1_1_PRELEAN.md](PS_B1_1_PRELEAN.md). It uses the fraction field of holomorphic functions on the actual half-plane D_rho, rather than a second tail-germ construction. The newer `MeromorphicOn.functionRing` API is not available in the pinned Mathlib 4.33 revision, so the plan avoids importing that newer module. The derivation is to be defined on holomorphic functions and extended to the fraction field by the quotient rule, with representative-independence proved explicitly.

Current PS-B1.1 state: prelean design prepared; exact pinned API signatures and the quotient-rule extension remain to be checked. No source has been admitted to CI yet. No `!=!` signal.

## PS-B1.1 implementation update

Two support modules have been added against the pinned Lean 4.33 / Mathlib db584cd6 foundation:

- `GermAlgebraBackport.lean`: minimal local backport of the germ algebra instance and coefficient algebra hom, because the pinned source has `Germ.Basic` but not the newer `Germ.Algebra` module.
- `MeromorphicFunctionField.lean`: meromorphic functions on a preconnected domain modulo `codiscreteWithin`, with the field inverse proof reduced to pinned `meromorphicOrderAt_ne_top_of_isPreconnected` and `codiscreteWithin_setOfPred_ne_zero`.

Native CI admission:

- Request: `partial-schanuel-b11-field-26eef74-e01-r1`
- Worker: `leaner-e-01`
- Target: `+PARTIAL_SCHANUEL.MeromorphicFunctionField:leanArts`
- Source commit: `26eef746e9ff15b4b2d2820493c8363edbb1445f`

The request is published. A matching workflow run has not yet been observed. This is a scoped field-construction check only; the induced derivation and exponential compatibility are not yet implemented. PS-B1.1 remains OPEN and no `!=!` signal is issued.

## PS-B1.1 source/CI work

The implementation now includes `GermAlgebraBackport.lean`, `MeromorphicFunctionField.lean`, and `DifferentialField_uncompiled.lean`. Two immutable requests were published to `randogelist/test/main` for `leaner-e-01`:

- `partial-schanuel-b11-field-26eef74-e01-r1` — field construction, source `26eef746e9ff15b4b2d2820493c8363edbb1445f`.
- `partial-schanuel-b11-deriv-cdb1c28-e01-r1` — descended derivation, source `cdb1c28c38d6b7eabb3ac6f54d7837e34b9b37bd`.

Neither matching workflow result has been observed yet. Both execution states are UNKNOWN. No CI pass, proof closure, or `!=!` signal is claimed. Continue from exact request-bound diagnostics when available; do not overwrite or reuse request IDs.


## Correction to PS-B1.1 field proof

The exact pinned Mathlib 4.33 connected-domain order theorem is `MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem` (requires `IsConnected U`), not `meromorphicOrderAt_ne_top_of_isPreconnected`. The field implementation now uses the correct theorem and requires `Fact (IsConnected U)`. See the correction in [PS_B1_1_PRELEAN.md](PS_B1_1_PRELEAN.md). The bridge remains OPEN.

## Additional bridge prelean documents

- [PS-B1.2 — constants and rational independence](PS_B1_2_PRELEAN.md)
- [PS-B1.3 — Ax differential inequality](PS_B1_3_PRELEAN.md)
- [PS-B2.1 — discrete and countable zero sets](PS_B2_1_PRELEAN.md)
- [PS-B2.2 — simultaneous countable exceptional set](PS_B2_2_PRELEAN.md)
- [PS-B3 — exact transcendence-degree equality](PS_B3_PRELEAN.md)

These are proof plans only. Their statuses remain OPEN pending the sequential implementation, native worker diagnostics and exact bridge closure criteria.

## PS-B1.1 mathematical refinement

The branch-function holomorphy input is now reduced to existing FDSP₂ results: `weight_entire`, `mixed_summable`, `LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable`, `LSeries_analyticOnNhd`, and `mixed_eval`. The abscissa bound is `≤ 1 - rho*log(rho)`, matching the exact half-plane `branchDomain rho`. See §18 of [PS-B1.1 PRELEAN](PS_B1_1_PRELEAN.md).

The exact connected-order API correction is recorded in §17. The source now uses `MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem` and `Fact (IsConnected U)`.

## Current PS-B1.1 native admission

A corrected immutable request was published after the latest static source corrections:

- Request: `partial-schanuel-b11-deriv-afe05cd-e01-r3`
- Worker: `leaner-e-01`
- Source: `afe05cd5a9eac17f55f3dc2414a35dfea31b582b`
- Target: `+PARTIAL_SCHANUEL.DifferentialField_uncompiled:leanArts`

This supersedes the earlier field/derivation admission candidates for the next source check. No matching execution result has been observed in this turn. Status is UNKNOWN; no compilation pass/failure and no `!=!` signal is claimed.


## Rearranged spine (current dependency authority)

See [SPINE_LAYOUT.md](SPINE_LAYOUT.md). Shared holomorphy and domain geometry feed independent functional Ax and numerical specialization paths. PS-B3 depends directly on the strengthened numerical specialization, not Ax. All six IDs and closure criteria remain frozen. Historical statuses above are retained as history; no bridge is promoted. Physical module relocation deferred to preserve active request bindings.


## Revised bridge partition — operator-authorized unfreeze

The operator explicitly unfreezes the six parent bridges. The mathematical root, assumptions, worker assignment, and evidence requirements are unchanged. Historical PS-B IDs remain traceable but are superseded for active counting.

| New ID | Endpoint | Old scope | Evidence status |
|---|---|---|---|
| PS01 | FDSP2 branch germ independence | B1.2 | native pass #1657 |
| PS02 | Common domain geometry | B1.1/B2.1 | native pass #1667 |
| PS03 | Branch and exponential observation holomorphy | B1.1/B2.2 | native pass #1668 |
| PS04 | Meromorphic field construction on connected domain with nontrivial codiscrete filter | B1.1 | native pass #1663 |
| PS05 | Descended complex derivation under same domain hypotheses | B1.1 | native pass #1665 |
| PS06 | Countable analytic zero sets | B2.1 | native pass #1664 |
| PS07 | Rational polynomial test countability | B2.1 | PRELEAN |
| PS08 | Universal countable analytic exclusion | B2.2 | candidate |
| PS09 | Actual domain filter nontriviality and branch embedding, including representative compatibility and exponential differential identity/nonvanishing | B1.1 | candidate/open |
| PS10 | Constant field and independence modulo constants | B1.2 | open |
| PS11 | Ax finite functional rank and observation selection | B1.3 | open |
| PS12 | Polynomial evaluation holomorphy, germ nonvanishing, simultaneous numerical specialization | B2.2 | open |
| PS13 | Exact numerical transcendence degree | B3 | open |
| PS14 | Final provider-free root assembly | root | open |

PS01–PS06 are historical native-verified endpoints at the stated source revisions, not a new verification of current main. PS02 and PS03 closure signals already issued; do not repeat. PS04–PS05 are explicitly generic conditional domain constructions, not proof of actual-domain filter nontriviality. PS09 must discharge that requirement. No final certification or provider assumption discharge is inferred.

Dependency graph: PS01+PS02+PS03 feed PS09 and PS12. PS04→PS05→PS09→PS10→PS11. PS06+PS07→PS08→PS12. PS12→PS13. PS11+PS12+PS13→PS14. PS09 also depends on PS02/PS03; PS10 depends on PS01. PS12 is independent of Ax. PS14 is the unchanged root. Retain all historical sources and requests. No new compilation requested by this rearrangement.


## PS09 prelean and native admission

Pinned Mathlib 4.33 lacks the later `Preperfect.codiscreteWithin_neBot` convenience theorem. The actual-domain proof now uses the pinned `Preperfect`/`IsPreconnected.preperfect_of_nontrivial` route together with `codiscreteWithin_eq_bot_iff` and `neBot_iff`. It proves that the actual branch half-plane is connected and its codiscrete filter is nontrivial. `ActualDomainField.lean` instantiates the meromorphic function field there, converts branch and exponential holomorphy to meromorphicity, and applies the derivative/nonvanishing lemmas to the actual observations.

PRELEAN assessment: admissible for scoped native verification. Request `partial-schanuel-ps09-domain-5e83487-e01-r1` submitted to `leaner-e-01` for `+PARTIAL_SCHANUEL.ActualDomainField:leanArts`, source `5e83487d29cefd7ceacc2e6245d0f559b5484bdc`. Execution result not yet observed. This is a work check, not bridge closure.

## Latest PRELEAN state

- **PS09 — PRELEAN ADMISSIBLE; submitted.** Actual-domain connectedness and nontriviality of codiscreteWithin (branchDomain rho) are derived using pinned 4.33 APIs. ActualDomainField.lean instantiates the field on the actual domain and embeds the analytic branch and exponential observations as meromorphic functions, including the exponential differential identity/nonvanishing candidates. Request: partial-schanuel-ps09-domain-5e83487-e01-r1, worker leaner-e-01, source 5e83487d29cefd7ceacc2e6245d0f559b5484bdc. Execution UNKNOWN.
- **PS10 — PRELEAN in progress; not yet admissible.** Constant-field proof plan is in [PS10_ConstantField_PRELEAN.md](PS10_ConstantField_PRELEAN.md). The analytic local-constancy and meromorphic order-propagation route is identified; the explicit ball/neighborhood construction remains to be implemented.
- **PS07/PS08 — submitted as combined PS-B2 work check.** Request partial-schanuel-psb2-e9fbb5f0-e01-r1, source e9fbb5f005927e658d68a00e34f5532982cd9c16; execution UNKNOWN at last observation.
- **PS09 does not close PS04/PS05 generically by itself; it discharges their domain side conditions and embeds the actual FDSP₂ observations.** Full PS09 closure still requires the exact source to compile and its stated theorems to be checked.

Current accounting at this update: 6/14 native-verified endpoints; 1/14 PRELEAN-admissible endpoint (PS09), already submitted; 3/14 endpoints in outstanding grouped submissions (PS07, PS08, PS09); 5/14 not yet admissible. No new !=! signal issued in this update.
## PRELEAN → CI fix → PRELEAN cycle (latest)

### CI diagnostics fixed

- PS09 R1 failed in run #1670: `DomainGeometry.branchDomain_nontrivial` used the wrong `Set.Nontrivial` constructor shape; the distinctness proof and codiscrete-filter contradiction were also malformed. `ExponentialCompatibility.exponential_derivative_germ` left representative-meromorphicity side goals from an under-specified rewrite.
- PS07/PS08 R1 failed in run #1669: the polynomial-addition induction case did not normalize pointwise `MvPolynomial.aeval` addition to the function-level addition required by `AnalyticOnNhd.add`.
- Corrections published: explicit complex witnesses and membership fields for `Set.Nontrivial`; linear arithmetic for distinctness; direct `codiscreteWithin_eq_bot_iff` contradiction; explicit arguments to `meromorphicDeriv_ofFun`; and `convert hp.add hq using 1 <;> ext z <;> simp` for the polynomial-addition case.

### Corrected native admissions

- PS09 R2: `partial-schanuel-ps09-domain-d61b5a6-e01-r2`, worker `leaner-e-01`, source `d61b5a6ea12212d62687513aa5b057b6a42cb067`, target `+PARTIAL_SCHANUEL.ActualDomainField:leanArts`. Last one-shot observation: queued; current state UNKNOWN.
- PS07/PS08 R2: `partial-schanuel-psb2-d61b5a6-e01-r2`, worker `leaner-e-01`, same source, target `+PARTIAL_SCHANUEL.PS_B2_Native:leanArts`. Last one-shot observation: in progress; current state UNKNOWN.

### PS10 prelean

`ConstantFieldPrelude.lean` implements the first four exact lemmas: derivative-zero/germ equivalence; existence of an analytic point for a meromorphic representative; restriction of codiscrete derivative vanishing to punctured neighborhoods; and isolated-zero upgrade to full-neighborhood derivative vanishing. Pinned declarations were inspected in Mathlib 4.33, including `analyticAt_mem_codiscreteWithin`, `mem_codiscreteWithin_iff_forall_mem_nhdsNE`, `AnalyticAt.deriv`, and `AnalyticAt.frequently_zero_iff_eventually_zero`.

PS10 local-ball extraction and meromorphic propagation remain open, so PS10 itself is not yet PRELEAN ADMISSIBLE. The helper module is submitted as a subordinate work check:

- Request `partial-schanuel-ps10-prelude-5ac52ad-e01-r1`, worker `leaner-e-01`, source `5ac52ada69ce68f358ccd855c54c07f3b0517ac6`, target `+PARTIAL_SCHANUEL.ConstantFieldPrelude:leanArts`.

### Current accounting

- Native-verified endpoints: 6/14.
- PRELEAN-admissible parent endpoints: 3/14 (PS07, PS08, PS09), already submitted.
- Additional submitted subordinate check: PS10 prelude (not counted as a parent endpoint).
- Parent endpoints not yet admissible: 5/14 (PS10 completion, PS11, PS12, PS13, PS14).
- Outstanding request execution states: UNKNOWN unless a request-bound terminal result is observed.
- No parent bridge closure signal issued by this cycle.
## PS10 — PRELEAN ADMISSIBLE and submitted

The constant-field implication is now implemented in ConstantFieldPrelude.lean. It proves that zero meromorphic derivative implies the element is represented by a complex constant, via: (i) derivative-zero/codiscrete germ equivalence; (ii) selection of an analytic point; (iii) codiscrete-to-punctured and punctured-to-full local derivative vanishing; (iv) a positive-radius ball construction and `IsOpen.exists_is_const_of_deriv_eq_zero`; (v) propagation of infinite meromorphic order on the connected domain; and (vi) conversion back to codiscrete germ equality.

Static API audit was performed against pinned Mathlib 4.33 for the metric ball, convexity, analytic differentiability, local constancy, and meromorphic order lemmas. A correction was made to respect that `meromorphicOrderAt_eq_top_iff` is a punctured-neighborhood statement. The actual FDSP₂ specialization `branchMeromorphicDeriv_constant_field` is included.

PRELEAN ADMISSIBLE. Submitted request `partial-schanuel-ps10-prelude-144c5da-e01-r2` to `leaner-e-01`, source `144c5dac464bced5c922a6c84353d10afab5d3e0`, target `+PARTIAL_SCHANUEL.ConstantFieldPrelude:leanArts`. Execution UNKNOWN. This does not close PS10 before a successful request-bound native result.

Current parent-endpoint accounting: 6/14 native-verified; 4/14 PRELEAN-admissible (PS07, PS08, PS09, PS10), with all four represented in outstanding native submissions; 4/14 not yet admissible (PS11–PS14). Previous requests remain immutable. No evidence promotion or closure signal.
## PS10 native diagnostic and PS11 PRELEAN update

- PS10 request `partial-schanuel-ps10-prelude-144c5da-e01-r2` finished failed in run #1674 (exit 1). The failure occurred in imported `DomainGeometry.lean` before `ConstantFieldPrelude.lean` could be checked. Exact errors: real-to-complex distinctness normalization in `branchDomain_nontrivial`; using a `NeBot` proof as a function in `branchDomain_not_discrete`; and failure to convert the codiscrete filter's `NeBot` goal to inequality with bottom. This is a dependency failure, not evidence that the PS10 constant-field proof itself passed or failed. The source correction is outstanding.
- **PS11 — PRELEAN IN PROGRESS, not admissible.** `PS_B1_3_PRELEAN.md` now fixes the exact one-derivation Ax inequality, rank-one contribution, field hypotheses, finite maximal-independent-subset extraction, and germ-transfer obligation. `AxOneDerivationInterface.lean` defines an explicit `AxOneDerivationTheorem : Prop` parameter and an adapter theorem; it does not introduce a global axiom or prove Ax.
- A separate public Lean 4.36 / Mathlib fc4f59 formalization was inspected as a proof blueprint only. It is not imported, independently verified, or compatible by assumption with the project's pinned Lean 4.33 foundation.
- PS11 remains not PRELEAN ADMISSIBLE until the right-half-plane-germ to meromorphic-germ transfer and finite label-selection theorem are implemented and statically audited, and PS10's constant-field dependency is natively verified.

Accounting unchanged: 6/14 historical native-verified endpoints; 4/14 PRELEAN-admissible endpoints (PS07–PS10); 4/14 not yet admissible (PS11–PS14). PS11 is in progress but is not counted as admissible. The PS10 R2 request failed; PS07/08 R2 and PS09 R2 have no new observation in this update. No parent closure signal issued.
## PS11 PRELEAN continuation — finite basis extraction

`FiniteGeneratorBasis.lean` is now registered in the PartialSchanuel Lake library. It uses pinned Mathlib's `exists_isTranscendenceBasis_between` to choose a transcendence basis from a finite generating set, then `IsTranscendenceBasis.cardinalMk_eq_trdeg` to identify its cardinality with the transcendence degree. The generic lemma requires an explicit faithful ℂ-action and algebraicity of the ambient field over the generated subfield.

This closes the abstract finite-value selection argument on paper: the Ax bound gives at least n+1 values in a finite independent basis, and `Finset.exists_subset_card_eq` shrinks it to exactly n+1. The conversion from selected values to the original `Nat ⊕ Nat` observation labels is still open.

### Germ-transfer route

For an analytic polynomial test g on connected Dρ:
- Right-half-plane germ zero means g vanishes on an entire sufficiently far-right open half-plane, not merely along a sequence. That open half-plane lies in Dρ and supplies a neighborhood of zeros. The pinned identity theorem `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero` then gives g=0 on Dρ.
- Codiscrete meromorphic-germ zero gives punctured-neighborhood zeros at every x∈Dρ via `mem_codiscreteWithin_iff_forall_mem_nhdsNE`. Analyticity and `AnalyticAt.frequently_zero_iff_eventually_zero` upgrade this to neighborhood vanishing at any chosen x; the same identity theorem gives g=0 on Dρ.
- Therefore the two relation tests agree for analytic functions on Dρ. The rightHalf filter-to-open-tail equivalence still needs its short pinned-filter Lean lemma, and the polynomial tests must be shown analytic on Dρ using PS12.

PS11 remains PRELEAN IN PROGRESS: the finite basis theorem is implemented but not natively checked; label lifting and the rightHalf tail adapter are not yet implemented. No submission and no `!=!` signal.
## PS10 corrected native admission

The PS10 R2 failure (#1674) was isolated to the imported `DomainGeometry.lean` dependency; `ConstantFieldPrelude.lean` was not reached. The reported errors in the real-part distinctness normalization and codiscrete-filter nontriviality proof have been corrected in the source. A fresh immutable request is now submitted:

- Request: `partial-schanuel-ps10-prelude-939531c-e01-r3`
- Worker: `leaner-e-01`
- Source: `939531c3af0118520c1dd259d4e226d699bf829e`
- Target: `+PARTIAL_SCHANUEL.ConstantFieldPrelude:leanArts`
- Execution: UNKNOWN.

## PS11 additional PRELEAN progress

- `FiniteGeneratorBasis.lean`: generic maximal-independent-subset extraction from a finite generating set, with cardinality identified by `IsTranscendenceBasis.cardinalMk_eq_trdeg`.
- `lift_finite_independent_values_to_labels`: candidate generic adapter lifting a finite independent set of values back to distinct labels in a finite observation family. Static source is present; native elaboration remains unverified.
- `GermTransferPrelude.lean`: proves `rightHalf` eventuality is an actual full right tail, proves `branchDomain_eventually_rightHalf`, and proves the analytic zero-equivalence between rightHalf and codiscrete germs on a connected domain by the pinned analytic identity principle.

These are substantial substeps, but PS11 remains PRELEAN IN PROGRESS because the finite generator basis must be instantiated on the exact generated intermediate field, the finite `n+1` shrink and label adapter must be assembled for `branchSupport I`, polynomial evaluation/germ compatibility must be integrated with PS12, and the explicit Ax theorem parameter must be applied to the actual meromorphic differential field after PS10 is verified.

Current accounting: 6/14 historical native-verified endpoints; 4/14 PRELEAN-admissible endpoints (PS07–PS10); 4/14 not yet admissible (PS11–PS14). The corrected PS10 R3, PS07/08 R2, and PS09 R2 requests are immutable and their current execution states remain UNKNOWN unless a request-bound terminal result is observed. No `!=!` signal issued.
## PS11 latest finite extraction update

`FiniteGeneratorBasis.lean` now contains both the generic finite transcendence-basis subset theorem and `lift_finite_independent_values_to_labels`. The latter chooses one label per selected value, proves injectivity from value equality, forms the label Finset, and transfers algebraic independence through an equivalence with the selected-value subtype. `GermTransferPrelude.lean` contains the analytic rightHalf/codiscrete zero-equivalence. These are source candidates only; no native verification has occurred.

Remaining PS11 assembly: shrink the finite basis to exactly n+1 values; instantiate the generic label map as `branchObservationGerm` over `branchSupport I`; prove polynomial evaluation commutes with the two germ maps using the pinned `MvPolynomial.induction_on`; instantiate the Ax theorem parameter with the actual branch meromorphic differential field and PS10 constant-field result. PS11 is still not PRELEAN ADMISSIBLE.

PS10 R3 remains the only new native admission in this update: request `partial-schanuel-ps10-prelude-939531c-e01-r3`, source `939531c3af0118520c1dd259d4e226d699bf829e`, worker `leaner-e-01`, target `+PARTIAL_SCHANUEL.ConstantFieldPrelude:leanArts`, execution UNKNOWN.

Accounting remains 6/14 historical native-verified; 4/14 PRELEAN-admissible (PS07–PS10); 4/14 not yet admissible (PS11–PS14). No new `!=!` signal.
## PS11 PRELEAN — exact finite observation assembly

`FiniteGeneratorBasis.lean` now includes exact-cardinality independent subset extraction and the combined `lift_exact_finite_independent_values_to_labels` theorem. The latter is designed to output exactly n+1 observation labels from a finite independent value set of size at least n+1.

`PolynomialGermCompatibility.lean` now includes `germ_aeval` and `polynomial_relation_transfer`; the analytic evaluation premise uses the pinned Mathlib 4.33 theorem `AnalyticOnNhd.aeval_mvPolynomial`.

Both modules are registered in the package Lake library. These are source candidates only; no native compilation has been performed. PS11 still lacks the concrete finite generator set inside the Ax intermediate field, the proof that this field is algebraic over the chosen finite set (by construction), and the actual Ax theorem application to the branch meromorphic differential field. PS11 remains not PRELEAN ADMISSIBLE.

PS10 R3 request `partial-schanuel-ps10-prelude-939531c-e01-r3` was submitted at source `939531c3af0118520c1dd259d4e226d699bf829e`; a one-shot workflow lookup returned no matching run, so execution remains UNKNOWN. No status promotion.

Current counts unchanged: 6/14 historical native-verified; 4/14 PRELEAN-admissible (PS07–PS10); 4/14 not admissible (PS11–PS14). No `!=!` signal.
## PS11 scoped native work checks submitted

The two independently prepared PRELEAN components have been admitted as scoped native work checks on worker `leaner-e-01`, both against source commit `241dcb72ae9e03ba30746b66d3ba07e11ad2fda4`:

- `partial-schanuel-ps11-finite-basis-241dcb7-e01-r1` → `+PARTIAL_SCHANUEL.FiniteGeneratorBasis:leanArts`.
- `partial-schanuel-ps11-germ-transfer-241dcb7-e01-r1` → `+PARTIAL_SCHANUEL.PolynomialGermCompatibility:leanArts`.

These are component checks, not admission or closure of parent PS11. Execution states have not yet been observed and remain UNKNOWN. The concrete finite generator set and Ax application are still outstanding.

Updated submission count: two new immutable PS11 component requests. No evidence promotion.
## PS11 concrete Ax field boundary

Added `PS11_CONCRETE_FIELD_ASSEMBLY.md` to make the ambient-field distinction explicit. Ax is applied in the full meromorphic differential field Kρ but returns a lower bound for the transcendence degree of the finite generated intermediate field L=ℂ(xᵢ,yᵢ). The finite transcendence-basis lemma must then be applied with L itself as its ambient field and with the finite observations viewed as elements of L. Applying its algebraicity premise to Kρ would be invalid because Kρ need not be algebraic over L.

The finite observation set inside L is indexed by Fin(n)×Bool. Its generated subfield is top by the definition of L; the remaining Lean work is to prove that equality with the pinned IntermediateField API and connect the labels back to Nat⊕Nat.

Current source corrections to FiniteGeneratorBasis and PolynomialGermCompatibility were made after the two initial PS11 requests. Those immutable requests still check commit 241dcb72ae9e03ba30746b66d3ba07e11ad2fda4; they do not check the corrected source. Fresh admission must bind the new source commit after PS11 is PRELEAN ADMISSIBLE.

PS11 remains PRELEAN IN PROGRESS, not admissible. Current parent counts unchanged: 6/14 historical native-verified; 4/14 PRELEAN-admissible (PS07–PS10); 4/14 not admissible (PS11–PS14). No closure signal.
## PS11 concrete Ax generator/application component — PRELEAN ADMISSIBLE and submitted

`ConcreteAxGenerators.lean` and `ConcreteAxApplication.lean` now assemble the finite intermediate field generated by the two observation rows, prove the lifted finite observations generate that field using pinned `IntermediateField.adjoin_induction`, extract a transcendence basis from the finite observations, and apply the explicit Ax theorem parameter to obtain exactly n+1 algebraically independent labels in `Fin n × Bool`.

Static API audit checked the pinned adjoin-induction cases, subset/algebraMap closure, top-field algebraicity instance, transcendence-basis extension/cardinality theorem, and finite subset/cardinality APIs.

Scoped native admission: `partial-schanuel-ps11-concrete-ax-0f91b36-e01-r1`, worker `leaner-e-01`, source `0f91b360feaea1a4cf8df3223c126c165cf03f4a`, target `+PARTIAL_SCHANUEL.ConcreteAxApplication:leanArts`. Execution UNKNOWN.

CORRECTION: `AxOneDerivationInterface.lean` is now decoupled from `ConstantFieldPrelude.lean`; it imports the pinned derivation API directly. The generic Ax component can therefore compile independently of PS10. The actual FDSP₂ field instantiation still depends on PS09/PS10.

Parent PS11 remains PRELEAN IN PROGRESS, not admissible. Still required: transfer selected observations from the generated-field subtype to Kρ via the injective intermediate-field inclusion (`AlgebraicIndependent.map'`); convert `Fin n × Bool` labels to `Nat ⊕ Nat` with an enumeration of I; instantiate the actual branch observations and prove the Ax hypotheses from PS01/PS09/PS10; obtain native success.

Current parent endpoint accounting unchanged: 6/14 historical native-verified; 4/14 PRELEAN-admissible parent endpoints (PS07–PS10); 4/14 not yet admissible (PS11–PS14). Additional PS11 component checks submitted: finite basis/germ transfer requests against the earlier immutable source, plus the current concrete Ax application request. No parent closure signal.
## PS11 actual FDSP₂ specialization — PRELEAN continuation

New source modules are registered in the opt-in `PartialSchanuel` Lake library:

- `ModConstantIndependence.lean`: derives Q-linear independence modulo ℂ from algebraic independence via the nonzero affine relation polynomial ΣqᵢXᵢ−c.
- `BranchValueIndependence.lean`: transfers the existing `branchGerms_independent` result into the actual meromorphic function field, using analytic rightHalf/codiscrete polynomial-relation equivalence.
- `ActualAxInstantiation.lean`: constructs the actual value/exponential elements in Kρ, supplies the PS09 exponential identity and nonvanishing, and uses the PS10 constant-field theorem as the explicit differential-field hypothesis.
- `ActualAxFromFDSP2.lean`: composes the finite Ax selection with the analytic germ transfer and returns |I|+1 algebraically independent mixed value/exponential rightHalf germs for every injectively indexed finite family.

CORRECTION: `exists_isTranscendenceBasis_between` expects `Algebra.IsAlgebraic (Algebra.adjoin ℂ S) K`, not the direct `IntermediateField.adjoin` type. `FiniteGeneratorBasis.lean` now exposes the correct ring-adjoin premise. `ConcreteAxGenerators.lean` converts the generated-top intermediate-field result through `IntermediateField.isAlgebraic_adjoin_iff_top` before invoking the pinned transcendence-basis theorem.

The connected PS11 source chain is now prepared, but not natively compiled. It remains conditional on the explicit `AxOneDerivationTheorem` parameter and the PS10 constant-field theorem. The final adapter from `Fin n × Bool` to the frozen `Nat ⊕ Nat` support and integration into `AxFiniteObservationProvider` remain. PS11 is still PRELEAN IN PROGRESS, not admissible. No CI admission or `!=!` signal was made in this cycle.

Accounting unchanged: 6/14 historical native-verified endpoints; 4/14 PRELEAN-admissible parent endpoints (PS07–PS10); 4/14 not yet admissible (PS11–PS14).

## 2026-12-18 — revised dependency architecture

The active dependency spine is now defined by `SPINE_LAYOUT.md`. This is an architectural correction; it does not promote any historical endpoint or alter immutable worker requests.

The former linear presentation conflated two logically separate conclusions. The frozen target still has three clauses, but their proof dependencies are now separated:

- **Lane V (Ax-free):** the existing FDSP₂ `branchGerms_independent` result gives algebraic independence of the full analytic value-germ family over C. Common-domain analyticity, polynomial/germ compatibility, and countable isolated-zero sets yield one countable exceptional set outside which all numerical values z_k are algebraically independent over Q. This proves rational linear independence as a consequence.
- **Lane C (Ax-free capstone):** the value sequence gives the aleph_0 lower bound for the generated observation field; countable generation gives the upper bound. Hence the exact transcendence degree clause can be completed without Ax.
- **Lane M (Ax-dependent):** the meromorphic differential field, constant-field theorem, authenticated one-derivation Ax input, and finite observation extraction remain necessary only for the finite mixed value/exponential bound |I|+1.

The active PS-B2.2 specification is replaced by the value-only simultaneous specialization construction. The active PS-B3 specification now uses the full value-family algebraic independence for its lower bound. Their previous mixed-family/finite-rank descriptions are superseded for those endpoints.

### Evidence boundary after rearrangement

- `branchGerms_independent` is present in source; its historical native evidence is not treated as a fresh build of the current source revision.
- Lane V: PRELEAN specification; no native verification from this update.
- Lane C: PRELEAN specification; no native verification from this update.
- Lane M: remains open and conditional on an authenticated Ax theorem; its prior PRELEAN and request history is retained.
- No new CI request was submitted. No request state was polled. No `!=!` closure signal, conditional-formal-closure signal, or final certification was issued.

This revision supersedes the earlier linear dependency presentation while preserving all historical PS01–PS14 evidence records and request bindings.


## 2026-12-18 — endpoint recalibration toward universal SCHANUEL

The canonical goal spine and hierarchy were corrected against the existing source endpoints. The prior U1 exact-realization suggestion is demoted from a proposed route to an unverified possibility: no existing endpoint currently states surjectivity or exact realization of arbitrary finite Q-linearly independent complex tuples.

The actual inventory is:

- `FDSP2_HYPERTRANSCENDENCE_GERMS`: algebraic independence over C of the indexed jet/ordinary-derivative germ family; selected branch values are a subfamily.
- `FDSP2_CONTINUUM_DILATIONS`: continuum-indexed independent dilation family over the coefficient field. Cardinality does not imply surjectivity onto C or arbitrary tuple realization.
- `PARTIAL_SCHANUEL`: conditional restricted finite mixed-rank |I|+1 result, with explicit Ax and numerical-specialization providers.
- `PAIRWISE_PARTIAL_SCHANUEL`: individual (z_k, exp(z_k)) pair independence route; the analytic argument is on paper, but the exponential-polynomial differential-operator lemma and Lean/native verification remain outstanding.
- `PARTIAL_PARTIAL_SCHANUEL`: full joint paired independence; PP-B1b remains open.

The Ax-free value-only specialization remains a useful independent component: it can give generic numerical algebraic independence of the value sequence and the aleph-zero lower bound, but not joint value/exponential independence or universal Schanuel.

Implication corrections:
- `PARTIAL_PARTIAL_SCHANUEL` implies `PARTIAL_SCHANUEL` and `PAIRWISE_PARTIAL_SCHANUEL`.
- Pairwise independence does not imply joint independence across distinct branch indices.
- No current restricted endpoint implies universal SCHANUEL.
- Universal SCHANUEL gives the classical |I| bound on a finite FDSP₂ tuple once its values are Q-linearly independent; it does not give the stronger +1 bound.

The universal bridge U remains a new, unidentified theorem obligation. First inspect the actual parameter maps and existing realization/invariance endpoints; do not assume exact realization, surjectivity, or exceptional-set avoidance.

No source theorem, native evidence, provider discharge, bridge closure, or certification is promoted by this recalibration.
