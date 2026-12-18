# P-Admission OZI — conditional formal closure admission plan

Status: revised two-input conditional closure prepared for native Lean submission; compilation result not observed.
Mode: parameterized conditional theorem plus separately axiomatized DUMMY instance.
Source branch: main.
Source head at preparation: c7a72c307248c5c1a1ca77c594b6d7da3e9d4fe2.
Package: Irrationality-operator.
Lake library: PAdmissionOZIConditional.
Toolchain: leanprover/lean4:v4.33.0.
Exact target: +PAdmissionOZIConditional.AdmissionCheck:leanArts.
Assigned worker: leaner-e-02.
Request: p-admission-ozi-conditional-closure-e02-1b2d860-r1.
Request publication commit in randogelist/test: cf3250d44f8e18c88869263eb0556c013b44d1d9.

## 1. Conditional theorem

The primary endpoint is
`PAdmissionOZIConditional.conditional_formal_closure`.
It takes two explicit hypotheses: C₀ cofinal zero-free continuation
of the fixed KINGS product (including the initial analytic certificate)
and the fixed-modulus untwisted PNT-AP residue-one provider. It returns
algebraic independence of the sequence `oddZetaReal`.

The separate
`DUMMY_oddZetaAlgebraicIndependence` declaration instantiates this
theorem using two named axioms. The two audit commands are separate:
the parameterized theorem should have no project mathematical axioms;
the DUMMY instance should expose exactly the two named inputs plus
Lean foundational axioms.

## 2. Source spine

- `Spine/Statement.lean`: odd-zeta sequence, rational polynomial
  observables, A₀/A₁/OZI and polynomial-kernel/algebraic-independence equivalence.
- `Spine/AlgebraicReceiver.lean`: minimal-polynomial composition theorem.
- `Spine/KINGSCore.lean`: fixed KINGS phase, prime progression,
  product, logarithmic-derivative series, rational phase collapse,
  and initial analytic certificate.
- `Spine/Endpoints.lean`: C₀, B and fixed-modulus PNT-AP endpoints.
- `Spine/AnalyticBridges.lean`: actual C₀ → B theorem.
- `Spine/ArithmeticBridge.lean`: actual B → A₀ theorem, conditional
  on the explicit PNT-AP provider.
- `Spine/Assumptions.lean`: two named DUMMY inputs.
- `Spine/Closure.lean`: parameterized conditional theorem and DUMMY
  instantiation.
- `AdmissionCheck.lean`: endpoint checks and separate axiom audits.

## 3. Mathematical/evidence boundary

The initial KINGS convergence, analyticity and logarithmic-derivative
identity remain explicit fields inside each C₀ witness. They are not
proved by zero-freeness alone. The two DUMMY inputs remain conjectural
or unresolved assumptions. Minimal-polynomial composition is proved
internally in `AlgebraicReceiver.lean`.

R1 native diagnostics for run 50331419832 identified KINGSCore elaboration defects: redundant tactic after field_simp, ZMod numeral coercion mismatch, complex normalization, and missing classical decidability. These have been corrected in the new source. No assistant-local Lean/Lake/kernel execution was performed. Fresh request: p-admission-ozi-conditional-closure-e02-5897de4-r2.
Request publication commit in randogelist/test: 048c358abb6555cbab4222c94f4c34060094d5ff.
The request publication acknowledgement is SUBMITTED only. A matching native result, both actual axiom outputs, and kernel verification remain pending.

## 4. Acceptance criteria

The immutable request above binds the exact source commit, package, target
and worker. Its publication acknowledgement is SUBMITTED only. A matching
native result must compile the full AdmissionCheck target, finish with exit
code zero, and retain both `#print axioms` outputs.

A pass establishes conditional compilation only. It does not prove
the two assumptions or unconditional odd-zeta algebraic independence.
