# M149–CX_GIGA_GP attachment · Native work pass r7

Source pin: `randogelist/attack-on-stokes` main at `56ef673d06b024a7a65477e09eb1261dc0efdf13` (source inspected 24 December 2026 UTC).

**Status: native work PASS for the combined target at the exact r7 source revision `75f8e8527fc5a217b131725df05f5a67e6b41164`.** The fixed scalar is the constructed paired-envelope family `envelopeW`. This is not a proof of admission for an independently prescribed analytical scalar without its factor-bound identification. It is not final certification, database admission or binary publication. Native execution is governed by the repository worker assignment contract.

## E01 — literal blank tape to arithmetic GIGA

`M149GIGAArithmetic.lean` imports `M149.Search` (Leaner 3, physical machine) and `RHRed.GIGAGP.M149`. Both definitions of `Comparisons` are literally the same:

```
U(q,t) = product of (q*j+1)^(t-j) for 1 <= j <= t, q*j+1 prime
A(q,n) = U(q,2*n^2)
B(q,n) = U(q,n*(n+q))^4
Admissible(q,n) = 2 <= q and (q+n)%2 = 0
```

The singleton identity `GIGA_GP (2^a) (Finsupp.single 2 b) ↔ a ≤ b` transfers the all-pairs condition. `blank_iff_allGIGA` is a direct two-way composition, not a detour through GRH. The original source reports `M149.blank_iff_comparisons` uses only the standard three Lean axioms. The GIGA theorem and the new composition must be audited in the combined workspace. This module does not import `M149.NativeCert` or `Conclusion`.

## E02 — real fixed scalar constructed from both envelopes

`M149GIGAEnvelope.lean` freezes a common row family, index, volume estimate and GPFit twist before the fixed scalar is defined. The source `Data.gp_family` and `Data.exists_gpFit` provide the row and twist choices. For this choice, `Data.gp_direct` and `Data.gp_inverse` give actual nonzero multipliers `Hdir`, `Hinv` by classical choice.

Write `q_i = D.𝔷(theta_i)/D.𝔷(1)`. The paired bounds concern `Hdir*q_i` and `Hinv/q_i`. Their products cancel `q_i` exactly. Set

```
A0(D) = gpPplus(D) * Hdir(D)
Zplus(D) = Hinv(D)
Wenv(Q,D) = A0(D) * Zplus(D)
```

The archimedean norm is controlled by multiplying the two envelope bounds. For every p-adic embedding, multiply the two local bounds, then multiply by the forced prime product bound. `gp_absorb` gives the exact table cost rather than a relaxed one. `factor_admission_of_bounds` packages this into the existing `FixedScalarGIGAAdmission` definition. `envelope_CX` fixes a specific source-derived family independently of *later* reduced-norm and table witnesses; `envelope_native` invokes the exact `fixedScalarGIGAAdmission_iff_nativeGIGACertificate` bridge for this same family.

This selects witnesses noncomputably from the actual paired row/volume envelopes. It is not a proof that a previously defined analytic scalar equals that choice. Nor does it claim that the upstream envelopes have no dependency on imported analytic results; inspect the new `#print axioms` output and import/dependency graph.

## E03 — full logical iff, with scope clearly separated

`M149GIGAConclusion.lean` additionally imports the already checked standalone M149 conclusion. It gives:

* `blank_iff_envelope_CX`: the iff for the concretely constructed Wenv. Both sides are separately supplied by existing proof spines. This is a logical equivalence, **not** an independent new proof of Dirichlet GRH or another arithmetic search reduction.
* `blank_iff_prescribed_CX_of_bridge`: the direct composition if an actual `AllGIGA ↔ CX_GIGA_GP W` bridge is proved.
* `blank_iff_prescribed_CX_of_identity`: if the intended analytic W equals Wenv pointwise.
* `blank_iff_prescribed_factors`: a more flexible receiving theorem, not demanding equality to the selected multipliers. Prove the original A0 and Zplus themselves come from some common row/twist choice and obey the two exact envelope bounds (`PrescribedFactorBounds`). This is the remaining normalization gate if those functions were prescribed independently.
* `equivalence_iff_admission`: because the existing imported `M149.nonhalting` theorem proves the physical machine never halts, the desired logical iff for any prescribed W is now equivalent to proving `CX_GIGA_GP W`. The M149 theorem is not a license to assert fixed-scalar admission for arbitrary W.

`M149.nonhalting` includes the previously reported native-decision axiom of the bounded comparison certificate. E01 deliberately does not require that theorem or this new conclusion module. Do not claim an axiom-free or kernel-only proof for E03 from the source read alone.

## Build and evidence

The isolated Lake package at `rh-red/m149/giga-attachment` registers both the new modules and the unchanged standalone Leaner-03 source through `srcDir`. The fixed Lean 4.33.0 toolchain and merged path manifest reuse the existing RHRed, KTheta6N and OZDIAsym packages. The native work-check target is `+M149GIGAConclusion:leanArts`, which imports both earlier modules. The independent targets `+M149GIGAArithmetic:leanArts` and `+M149GIGAEnvelope:leanArts` may also be checked separately. Record matching compiler output and `#print axioms` receipts. Do not conflate definitionally identical comparison predicates with a new equivalence to the prescribed scalar. The current packet is not a standalone copy of Mathlib or the existing upstream corpus.

Source references (all in the pinned repository):
- `rh-red/m149/leaner-03/M149/{Core,Product,Search}.lean`
- `rh-red/m149/leaner-03/{Conclusion.lean,AXIOMS.txt,evidence/CheckProof.txt}`
- `rh-red/RHRed/GIGAGP/M149.lean`
- `rh-red/RHRed/GIGAGP_E01/CX_GIGA_GP.lean`
- `rh-red/RHRed/GIGAGP_E01/Spine/{Shared,Rows,Envelope,Direct,Inverse,Budget}.lean`
- `urh-giga-prelean/PRELEAN_PASS19_ALL_PRIME_QUOTIENTS.md`

Next exact target: authenticate the independently specified analytic A0 and Zplus by `PrescribedFactorBounds`. If they are defined to be the constructed paired-envelope factors in this packet, this gate is satisfied by the construction; if they are otherwise specified, prove their actual factorization and norms instead of silently redefining them.

## Native r1 evidence and repair

Source `43f63d85c3b802526ad85d2856520824eaf67e76`, request `m149-giga-attachment-43f63d8-e03-r1`, Leaner-03, [run 51472089547, job 159063652833](https://github.com/randogelist/test/actions/runs/51472089547/job/159063652833), attempt 1.

- `M149GIGAArithmetic` built successfully. Both `comparisons_eq` and `blank_iff_allGIGA` report exactly `propext`, `Classical.choice`, and `Quot.sound`.
- The historical standalone `Conclusion` rebuilt successfully with its reported native finite-evaluation trust axiom. No change to those files.
- The requested combined target exited 1 in three upstream GIGA E01 modules: `Short` (generic submodule typeclass elaboration), `Triangle` and `Lift` (implicit scalar action/coercion elaboration). The envelope and combined attachment were not compiled.
- R2 prepares proof-body-only changes using the concrete restricted-scalar index construction and explicit pointwise scalar equalities. No theorem statements, scalar choices or bounds are weakened. The r2 native result must be checked independently.

## Native r2 evidence and repair

Source `e7b18c3240f793a2c08bda370817e8ef90087989`, request `m149-giga-attachment-e7b18c3-e03-r2`, Leaner-03, [run 51473396111, job 159068106738](https://github.com/randogelist/test/actions/runs/51473396111/job/159068106738), attempt 1: the combined build exited 1. Short and Lift reached the deterministic 4,000,000-heartbeat limit at declaration elaboration; Triangle additionally exposed an unconstrained Hecke-operator metavariable. R3 binds the chosen operator `p ϑ i` explicitly, uses a typed pointwise adjoint identity, and raises only the three affected declarations' heartbeat limits to 16,000,000. The mathematical statements and chosen scalar are unchanged. No promotion of E02/E03 before the new native result.

## Native r3 evidence and repair

Source `69a5dc826cc7b5e8d37df0db3012cc2f9a91e134`, request `m149-giga-attachment-69a5dc8-e03-r3`, Leaner-03, [run 51474550763, job 159071949659](https://github.com/randogelist/test/actions/runs/51474550763/job/159071949659), attempt 1: the combined build exited 1. R3 exposed a syntax placement issue and a typeclass timeout in Short, an elaboration timeout in Lift, and principal-form/triangle-form coercion and determinant-map inference errors in Triangle. R4 uses explicit canonical submodule instances and typed restricted-scalar maps; isolates the adjoint equality in a generic linear-algebra lemma; binds the principal-form inner product, finite index, and chosen determinant operator types explicitly. It tunes typeclass heartbeats locally rather than further increasing overall elaboration budgets. All original mathematical theorem statements are unchanged. The new native result is pending.

## Native r4 evidence and repair

Source `463b92b35f60001ec6c1766af2b985b90de62fdf`, request `m149-giga-attachment-463b92b-e03-r4`, Leaner-03, [run 51477040732, job 159080280335](https://github.com/randogelist/test/actions/runs/51477040732/job/159080280335), attempt 1. Short, Triangle and Lift all built. The combined target still exited 1 in `GIGAGP_E01.main` (real-valued height inferred as Nat, ambiguous cast membership, singleton set and product simplification) and `Spine.Direct` (deterministic elaboration limit). R5 fixes the height type in main and its duplicate in Index, uses one explicit cardinality identity for the same embedding set, and fixes the direct-envelope row type, canonical inner-product instances, twist parameters and local elaboration options. No new mathematical assumption or altered target.

## Native r5 evidence and repair

Source `ed9255d74c2120c3a8462ece854184821d12d0a6`, request `m149-giga-attachment-ed9255d-e03-r5`, Leaner-03, [run 51478063971, job 159083684984](https://github.com/randogelist/test/actions/runs/51478063971/job/159083684984), attempt 1. Both remaining compilations now completed elaboration far enough to expose isolated goals: `main` needs the explicit integer-one cast and equality of the embedding-product integrands; `Direct` needs pointwise multiplication of the local cost functions before ring normalization. R6 supplies these exact equalities, preserving all inputs and outputs. Neither combined target nor the original prescribed scalar is certified by this repair.

## Native r6 evidence and repair

Source `750954eedd067705fccaf9fc538739ec569476c6`, request `m149-giga-attachment-750954e-e03-r6`, Leaner-03, [run 51478520906, job 159085185364](https://github.com/randogelist/test/actions/runs/51478520906/job/159085185364), attempt 1. Both `GIGAGP_E01.main` and `Spine.Direct` now built. The only required failing module was `Spine.Index`, at the final real-height balance conversion. R7 replaces proposition-level conversion with the same explicit real inequality/transitivity and normalized ring equality technique already verified in `gp_certificate_arch`. No statement or scalar changes. The full conclusion is still awaiting native verification.

## Native r7 work-pass receipt

- Source: `75f8e8527fc5a217b131725df05f5a67e6b41164`
- Scheduler commit: `85e701b42d05f91b9fe180de851704544f1d09fc`
- Immutable request: `m149-giga-attachment-75f8e85-e03-r7`
- Package: `rh-red/m149/giga-attachment`
- Target: `+M149GIGAConclusion:leanArts`
- Worker: `leaner-e-03` (Leaner-03); [run 51478992528, job 159086760063](https://github.com/randogelist/test/actions/runs/51478992528/job/159086760063), attempt 1
- Native phase `build`, exit code 0; completed 2026-12-24 01:06:45 UTC. Lake reported 10,039 completed jobs (not a claim that every job was rebuilt from scratch).

The native log reports the following axiom sets:

| Endpoint | Axioms |
| --- | --- |
| `M149GIGAAttachment.blank_iff_allGIGA` (r1, unchanged source imported in r7) | Standard three |
| `GPArithmetic.M149Envelope.factor_admission_of_bounds` | Standard three |
| `GPArithmetic.M149Envelope.prescribed_CX_of_factor_bounds` | Standard three |
| `GPArithmetic.M149Envelope.envelope_CX` | Standard three |
| `GPArithmetic.M149Envelope.envelope_native` | Standard three |
| `M149GIGAAttachment.blank_iff_prescribed_CX_of_bridge` | Standard three |
| `M149GIGAAttachment.blank_iff_envelope_CX` | Standard three + M149 finite native-decision axiom |
| `M149GIGAAttachment.blank_iff_prescribed_CX_of_identity` | Standard three + M149 finite native-decision axiom |
| `M149GIGAAttachment.blank_iff_prescribed_factors` | Standard three + M149 finite native-decision axiom |
| `M149GIGAAttachment.equivalence_iff_admission` | Standard three + M149 finite native-decision axiom |

Standard three = `propext`, `Classical.choice`, `Quot.sound`. Additional axiom = `M149.Bounded.cert._native.native_decide.ax_1_1`. The full equivalence imports the existing nonhalting proof, while the direct arithmetic iff and the separately constructed fixed-envelope admission do not depend on that finite native evaluation. This report is scoped to the exact source, request, worker, target and native run above; this documentation-only revision does not constitute a new native work pass. The original prescribed analytical `A0*Zplus` requires `PrescribedFactorBounds` or the explicit identity bridge unless defined to be the constructed factors.
