# TPC: consecutive conjectural closures

Status: prepared conditional Lean spine; native verification pending.

The subsequent [project axiom closure atlas](PROJECT_AXIOM_CLOSURE_ATLAS.md)
supplies these initial conjecture interfaces from existing registered anchor
admissions and extends the chain through Weil margins, weighted exhaustion,
and a numerical TPC/project-zero-loss certificate. Its QQRH, PLSI, Cayley,
HVR, and arithmetic closure attachments reuse the actual project objects.

## Selected construction

Start from the literal twin-prime goal and attach consecutive equivalent
closure statements. Keep one fixed arithmetic readout throughout the core:

    a(n) = Lambda(n) / log(n), for n >= 2.

The existing prime gate is max(0, 2*a(n)-1) for n >= 2 and zero otherwise.
Its shifted-pair trace F(X) counts twin starts n < X exactly.

| Node | Closure statement | Adjacent bridge |
| --- | --- | --- |
| C0 | TwinPrimeConjecture | TPC_IFF_TRACE |
| C1 | TraceUnbounded a | TRACE_IFF_UNIFIED |
| C2 | UnifiedTraceCertificate a | UNIFIED_IFF_GRAM |
| C3 | UnifiedGramCertificate a | GRAM_IFF_HXY |
| C4 | HXYClosure a | HXY_IFF_EDGE |
| C5 | EdgeSaturation a | CANONICAL_EDGE_IFF_SPECTRAL_PAIRS |
| C6 | CofinalSpectralPairs chi (criticalAnchor chi) | SPECTRAL_PAIRS_IFF_ORDERED_PROJECT |
| C7 | OrderedProjectClosure chi | Terminal project closure |

C0 through C5 are equivalent without a new arithmetic hypothesis. The
canonical readout is exact by definition. For another fixed readout, the
core theorem takes ExactRatioReadout as its shared background.

The existing arithmetic GGH and GP tail predicates are additional equivalent
nodes at C5. This identifies the arithmetic predicates already in this package;
it does not assert a transfer of the full NSE operator theory.

The core chain records each adjacent equivalence. The project structure
also records the useful end-to-end equivalence. Neither structure asserts
the truth of any node. A terminal closure is supplied separately.

## Exact project endpoint

OrderedProjectClosure chi means:

    exists H : OrderedAnchor chi,
      H.value = criticalAnchor chi
      and CofinalSpectralPairs chi H.value.

This refers to the actual existing project objects. OrderedAnchor records
the inner sharp AHVRPNT limit for each compact test and then the outer
expanding-support limit. CofinalSpectralPairs uses the normalized Abel
readout of that same anchor at the logarithmic frequencies n and n+2.
The endpoint definition contains no TwinPrimeConjecture conjunct.
Under the reconstruction background below, this endpoint is exactly
TPC-equivalent. It gives the same arithmetic strength a project-native
representation on which subsequent conjectures can act.

## Background needed for the final equivalences

Three inputs have distinct roles:

1. SharpReconstruction chi supplies the inner limit for each fixed test.
2. AnchorCutoffLimit chi supplies the outer compact-cutoff limit.
3. AnchorRatioLimit chi identifies the normalized Abel limit with
   Lambda(n)/log(n), for every n >= 2.

The C5 <-> C6 bridge uses the ratio-limit input. The C6 <-> C7 bridge
uses sharp reconstruction and the cutoff-limit input. The theorem
TPC_IFF_ORDERED_PROJECT states the exact end-to-end equivalence under
all three inputs.

AHVRPNT_UNCONDITIONAL supplies SharpReconstruction for the primitive
modulus-one character. It does not silently supply the other two inputs.

## Two named conjectural bridges

For the principal character chi = 1:

    CONJECTURE_AHVRPNT_TPC_RECONSTRUCTION:
      SharpReconstruction chi ->
        (AnchorCutoffLimit chi and AnchorRatioLimit chi).

    CONJECTURE_AHVRPNT_TPC_ORDERED_PROJECT:
      SharpReconstruction chi ->
        (AnchorCutoffLimit chi and AnchorRatioLimit chi) ->
          OrderedProjectClosure chi.

The first is an explicitly conjectured reconstruction bridge. The second
consumes that reconstruction and conjectures shifted-pair closure on the
same project object.
They are not consequences proved by the consecutive equivalence chain.
Each is isolated so it can later be replaced by a project theorem or
refined into smaller named analytical obligations.

In particular, the first bridge is currently stated from sharp reconstruction
alone. If its proof requires an RH/QQRH/PLSI conservation input, that input
must be added visibly to the bridge. The present file does not establish
that stronger project hypothesis from AHVRPNT.

The parameterized receiving theorem is:

    AHVRPNT_UNCONDITIONAL
      + PrincipalReconstructionConjecture
      + PrincipalProjectClosureConjecture
      -> TwinPrimeConjecture.

Only the separate admitted module asserts the two conjectures. Its final
wrapper additionally reuses the already existing ahvrpntUnconditional
admission. Axiom-report commands are included for the native worker to expose
this dependency split.

## Next successive attachments

The next analytical work should target named bridges on the same objects:

- Replace the reconstruction conjecture by the precise cutoff/summability
  and full-zero-to-critical-zero Abel matching theorems. A realized QQRH or
  PLSI spectral-conservation endpoint can be connected here through its
  actual principal-RH coverage and the explicit RH-to-Abel adapter.
- Attach a shifted Hilbert-projection closure to C7. For nested dense
  finite-dimensional projection spaces, write C_N = P_(N,k) + E_(N,k),
  with E_(N,k) >= 0 and E_(N,k) -> 0 for each fixed N. Then the B-Tier
  node 'for every B,R there exist N>=R,k with P_(N,k)>B' is equivalent
  to unbounded twin correlation and hence TPC.
- The fixed projection used in the existing compensated-projection note
  supplies only P_N <= C_N. Its unboundedness is sufficient for TPC; an
  equivalence requires an additional capture theorem. Exhaustive budgets
  provide one exact route. A prescribed smaller budget needs its own
  approximation estimate.

These are further analytical work units, not additional implemented Lean
equivalences in the present batch. No TPC <-> Universal RH or TPC <-> QQRH
claim is made. The project hypotheses provide adapters or a conjectured
terminal closure, according to their exact declared strength.

## Source and native work target

- [ConjecturalClosureCore.lean](AttackOnTPC/ConjecturalClosureCore.lean)
- [ConjecturalClosureProject.lean](AttackOnTPC/ConjecturalClosureProject.lean)
- [ConjecturalClosureAdmitted.lean](AttackOnTPC/ConjecturalClosureAdmitted.lean)

Package: attack-on-tpc.
Target: +AttackOnTPC.ConjecturalClosureAdmitted:leanArts.
Assigned worker: leaner-e-12, under the user's existing TPC assignment.

This is a new work target. The earlier UnifiedTraceAdmitted request remains
immutable and has its own source binding. A successful native work check
would verify this conditional source and its reported dependencies; it
would not discharge either conjectural bridge or establish unconditional TPC.
