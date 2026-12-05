# AHVRPNT-only Dirichlet PLSI target

Status: ASSEMBLED_NOT_NATIVE_VERIFIED

Branch: `langlands-angle`

Primary source:
`LanglandsAssembly/AHVRPNTOnlyAxiomAssembly.lean`

Audit source:
`LanglandsAssembly/AHVRPNTOnlyAxiomAssemblyAudit.lean`

## Root arithmetic assumption

The only nonstandard arithmetic axiom allowed in the final closure is

```lean
AHVRPNTSharpCutoff.ahvrpntUnconditional :
  AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL
```

This is the premise-free version of the exact historical AHVRPNT reconstruction
conclusion, uniformly over primitive Dirichlet characters.

No RH, GRH, Dedekind-RH, Grand-RH, PLSI-conservation, AHVR resolvent, HVR,
Ramanujan, or zero-free statement may be introduced as an additional axiom.

## Five elimination targets

The current conditional sharp proof has exactly five construction targets:

1. `LocalDualityTarget`
   - construct compact-cutoff continuous linear functionals;
   - derive local L1 boundedness by Banach-Steinhaus.

2. `MovingAbelTarget`
   - prove the moving-width sharp partial-summation inequality;
   - include the continuous principal pole subtraction, fractional-cutoff
     remainder, completion correction, and contraction coefficient.

3. `FixedTailTarget`
   - prove the fixed-abscissa Abel tail bound from subpolynomial cancellation.

4. `HarmonicLiftTarget`
   - construct the locally-L1 harmonic limit on Re(s)>1/2;
   - construct its holomorphic conjugate and normalize it by the Euler-product
     identity on Re(s)>1.

5. `ExactNormalizationTarget`
   - identify the literal completed Dirichlet function with an exact
     `PoissonLelong.DirichletHarness`;
   - prove the nonzero anchor at s=2 without using GRH.

These are theorem obligations, not admitted inputs.

## Assembled implication

For any actually constructed `AnalyticClosure A`:

```lean
AHVRPNT_AXIOM_TO_DIRICHLET_PLSI_OF_ANALYTIC_CLOSURE A :
  DirichletPLSIConclusion A
```

and

```lean
AHVRPNT_AXIOM_TO_PRIMITIVE_DIRICHLET_GRH_OF_ANALYTIC_CLOSURE A :
  PoissonLelong.PrimitiveDirichletGRH
```

The mathematical spine is

```text
AHVRPNT
  -> LocalL1Bound
  -> SubpolynomialCancellation
  -> FixedAbscissaCauchy
  -> HolomorphicResponseLimit
  -> RightZeroExclusion
  -> PrimitiveDirichletGRH
  -> primitive Dirichlet PLSI conservation
```

## Final target proposition

```lean
AHVRPNTOnlyDirichletPLSITarget : Prop :=
  ∃ A : AnalyticClosure, DirichletPLSIConclusion A
```

The existential is deliberate. A conditional theorem taking `A :
AnalyticClosure` is not a closure of this target. The target is closed only
after an actual provider family is constructed by theorem.

## Pass contract

A successful work-level pass requires:

- all five target propositions constructed without new nonstandard axioms;
- a concrete `AnalyticClosure` inhabitant;
- the existential `AHVRPNTOnlyDirichletPLSITarget` proved;
- native Lean compilation on an explicitly assigned E worker;
- theorem-level `#print axioms` showing the AHVRPNT root as the sole
  nonstandard mathematical axiom of the final Dirichlet-PLSI theorem.

Native work-check is still distinct from final certification.
