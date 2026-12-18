# P-Admission OZI — strengthened PreLean admission plan

Status: SOURCE PREPARED; not submitted and not compiled.
Mode: DUMMY conditional closure with closed analytic and arithmetic bridges.
Source branch: main.
Current source head before this plan refresh: 96143c8442e9f8eb59b82264a4e8c5a696a393a1.
Package: Irrationality-operator.
Lake library: PAdmissionOZIConditional.
Toolchain: leanprover/lean4:v4.33.0.
Exact target: +PAdmissionOZIConditional.AdmissionCheck:leanArts.
Preferred native worker from the previous assignment: leaner-e-02.

## 1. Scope

This package is isolated from the unfinished original PAdmissionOZI
implementation. It now retains two actual theorem bridges rather than
assuming them as opaque implications:

- C₀ → B: analytic continuation and zero-residue theorem.
- B → A₀: rational-phase/PNT-AP contradiction theorem.

The package remains conditional and DUMMY-tagged.

## 2. Source graph

- `Spine/Statement.lean`: odd-zeta values, polynomial observables,
  A₀/A₁/OZI statements, and polynomial-kernel equivalence.
- `Spine/KINGSCore.lean`: fixed KINGS prime progression, phase,
  Euler product, logarithmic-derivative series, rational phase collapse,
  and initial analytic certificate type.
- `Spine/Endpoints.lean`: C₀ as zero-free continuation of the fixed
  KINGS product; B as zero residue for the fixed KINGS series; fixed
  untwisted PNT-AP endpoint.
- `Spine/AnalyticBridges.lean`: actual C₀ → B theorem.
- `Spine/ArithmeticBridge.lean`: actual B → A₀ theorem, conditional
  only on the explicit untwisted PNT-AP provider.
- `Spine/Assumptions.lean`: three substantive remaining assumptions.
- `Spine/Closure.lean`: conditional OZI assembly.
- `AdmissionCheck.lean`: declaration checks and `#print axioms`.

## 3. Remaining assumptions

Exactly three substantive axioms are intended:

1. `CX_STRONG_POLYNOMIAL_KGRH_ZERO_FREE_COFINAL`.
2. `CX_UNTWISTED_KINGS_PNT_AP`.
3. `AX_MINIMAL_POLYNOMIAL_COMPOSITION`.

C₀ witnesses carry `KINGSInitialAnalyticCertificate` explicitly.
Thus initial summability, analyticity and the initial product/logarithmic
derivative identity are visible proof obligations, not silently inferred
from zero-freeness.

## 4. Static preparation

- Lake library is opt-in and excluded from defaultTargets.
- Toolchain remains pinned to Lean 4.33.0.
- The new source modules are included by the recursive Spine glob.
- The default target remains FamilyCertificate.
- No local Lean/Lake/kernel execution was performed.
- Native compilation and kernel checking remain pending.

## 5. Acceptance criteria

A future native run must bind the exact source commit, package, target and
worker; compile the complete AdmissionCheck target; finish with exit code
zero; and retain the complete `#print axioms` output.

A pass establishes conditional compilation only. It does not prove the
three remaining assumptions or unconditional odd-zeta algebraic
independence.
