# P-Admission OZI — PreLean admission plan

Status: corrected source submitted to native work CI; compilation result not observed.
Mode: DUMMY conditional closure.
Source branch: main.
Submitted immutable source commit: 76547b726477a467181d30b0b68f869752f47b79.
Package: Irrationality-operator.
Lake library: PAdmissionOZIConditional.
Toolchain: leanprover/lean4:v4.33.0.
Exact target: +PAdmissionOZIConditional.AdmissionCheck:leanArts.
Assigned worker: leaner-e-02.
Request: p-admission-ozi-dummy-e02-76547b7-r3.
Request publication commit in randogelist/test: 964a3ee8e28c2fcb55ecfb02cdb957acf984f807.

## 1. Scope

This target checks only the conditional receiver. It does not claim
unconditional odd-zeta algebraic independence and does not close the
Apéry/SOLOBOLO/HVR-to-C₀ mathematical frontier.

The existing PAdmissionOZI research package is not imported. The DUMMY
package is isolated so that the admission test does not inherit its current
uncompiled source defects.

- `PAdmissionOZIConditional/Spine/KINGSCore.lean` defines the fixed prime progression, Euler product and logarithmic-derivative series.
- `PAdmissionOZIConditional/Spine/Endpoints.lean` defines C₀ as zero-free continuation of that fixed product and B as zero residue for that fixed prime series.
- `PAdmissionOZIConditional/Spine/AnalyticBridges.lean` proves C₀ → B.

## 2. Source graph

- PAdmissionOZIConditional/Spine/Statement.lean
  Defines the odd-zeta value sequence, rational polynomial observables,
  A₀ irrationality, A₁ transcendence, OZI kernel criterion, and the
  algebraic-independence receiver equivalence.
- PAdmissionOZIConditional/Spine/Assumptions.lean
  Contains the explicitly declared DUMMY assumption ledger.
- PAdmissionOZIConditional/Spine/Closure.lean
  Assembles the conditional conclusion from the named assumptions.
- PAdmissionOZIConditional/main.lean
  Imports the complete spine.
- PAdmissionOZIConditional/AdmissionCheck.lean
  Checks the theorem and each named assumption, then invokes #print axioms.

## 3. Axiom audit

There are six axiom declarations in the current source:
- two abstract proposition-name declarations (StrongPolynomialKGRHZeroFreeCofinal and WeakPolynomialKingsAdmission);
- four substantive named assumptions:
  CX_STRONG_POLYNOMIAL_KGRH_ZERO_FREE_COFINAL,
  AX_B_TO_A0_PNT_AP,
  AX_MINIMAL_POLYNOMIAL_COMPOSITION.

The #print axioms output, not this source count, is authoritative for
the final transitive dependency list. The three substantive assumptions
are intentionally admitted in DUMMY mode. No assumption is promoted to
a theorem by compilation.

## 4. Static checks completed

- All package Lean source modules were read back at the observed source head.
- The package is registered as an opt-in lean_lib.
- Its roots include main and AdmissionCheck.
- Its globs include both roots and the complete Spine namespace.
- The project default remains FamilyCertificate; DUMMY is not a default.
- No explicit sorry or sorryAx was found in the five package modules.
- The package uses the project's pinned Lean 4.33.0 toolchain.

## 5. Execution boundary

The project contract requires an explicit user-authorized immutable request
to randogelist/test/main, with exact repository, full commit, package,
target and worker fields. A publication acknowledgement is only SUBMITTED.
The immutable request above has been published. Its publication acknowledgement is SUBMITTED only; it is not evidence of QUEUED, RUNNING or FINISHED. This revision corrects the constant-polynomial contradiction in Statement.lean using the actual evaluation equality to derive c = 0 before contradicting c ≠ 0.

The adopted provider observation says production admission is disabled and
the production coordinator is unimplemented/unverified. Therefore the source candidate is submitted for a native work pass, but production theorem admission/certification remains unavailable. No local Lean/Lake/kernel execution, GitHub-hosted
Lean fallback, CI polling, or evidence promotion is permitted.

## 6. Acceptance criteria

A future native run must:
1. bind the exact source commit, package, target and worker;
2. compile the exact target with the pinned toolchain and compatible native
   dependency foundation;
3. finish with exit code zero;
4. emit the complete #print axioms output;
5. show only the explicitly intended DUMMY assumptions and foundational
   Lean axioms;
6. retain the request-bound native diagnostics.

A pass establishes conditional compilation only. It does not establish
C₀, B→A₀, minimal-polynomial composition, or OZI unconditionally.
