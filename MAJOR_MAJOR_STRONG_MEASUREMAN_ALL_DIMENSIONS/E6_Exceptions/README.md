# E6 · Consequence

The exceptional sets may depend on viscosity. The packet’s further meagreness claim for breakdown requires a lower-semicontinuous lifespan, the stated characterization of global regularity, and full support.

Public module [MMExceptions.lean](MMExceptions.lean) · Lean declaration [sparse_exceptions](../dependencies/MMExceptions.lean)

The proof of both nullities uses the project’s null ideal and the original witness readout. It compiles with Lean alone and has no axiom dependencies. The measure specialization applies it to the supplied probability law. E5 supplies a frontier in the assembled theorem. [Native proof](TraceExceptions.lean) · [Measure specialization](../dependencies/MMExceptions.lean)

## Extract both null sets

Take the `FrontierSchema D μ M` from E5 and specialize it to a case `i` and positive viscosity `ν`. With the `StrongMeasureman.AllDimensions` namespace open, apply the consequence to that frontier.

```lean
obtain ⟨hBreak, hLiftGap⟩ :=
  sparse_exceptions (μ i) (M i ν) (frontier i ν)
```

Here `hBreak` says the complement of the regular set is null. `hLiftGap` says the regular data outside the selected trace image have measure zero. The proof uses measurability and full mass of the trace image to make its complement null. Soundness puts breakdown in that complement, and the lift gap lies there by definition. Report the two equalities with the same case, viscosity and law. A null exceptional set can still contain individual data. [E5 frontier](../E5_Frontier/README.md) · [Proof of the two nullities](../dependencies/MMExceptions.lean)

For the optional topological conclusion, write breakdown as the countable union of the finite-lifespan sets `{a | T*(a) ≤ m}` for positive integer horizons. Lower semicontinuity makes each set closed, and full support gives every nonempty open set positive measure. Each closed null set therefore has empty interior, so their union is meagre. This argument concerns breakdown alone.

## B-Tier work index

[Node 17 assembly instructions, companion tasks and project endpoint index](B-Tier/INSTRUCTIONS.md)

| Paper node | Inputs | Work to do |
|---|---|---|
| [17 · Sparse exceptions](B-Tier/node_17_sparse_exceptions.txt) | [16](../E5_Frontier/B-Tier/node_16_frontier.txt) | Apply the frontier at the chosen viscosity to deduce that the breakdown set and the regular-but-unadmitted set each have measure zero. |

## Companion packets

- [19 · Universal constructive admission](B-Tier/node_19_universal_constructive_admission.txt) — Independent question about admission of every datum.
- [20 · Heisenberg–Ehrenfest witness](B-Tier/node_20_heisenberg–ehrenfest_witness.txt) — Independent question about the existence of an exceptional witness.

### Conditional Lean result for node 20

On the unit three-torus, `T3_HEISENBERG_EHRENFEST_OBSTRUCTION ν hν hpass` requires a single physical witness. At that viscosity, one smooth original datum must have infinite supremum of its canonical cutoff actions on one finite positive horizon. It concludes `¬ NSE_B ν` and failure of surjectivity of the selected global trace. The pointwise theorem also bounds that datum’s maximal lifespan by the same horizon. The witness assertion has the Lean name `TorusHeisenbergEhrenfestConjecture ν hν`. The theorem `torus_conjecture_iff_not_nseB` proves that its existence is equivalent to failure of universal smooth unforced periodic regularity at that viscosity. Constructing the witness remains open. A single exceptional datum is compatible with node 17’s zero-measure conclusion. [Periodic theorem](TorusHeisenbergEhrenfest.lean) · [Node 20 instructions](B-Tier/INSTRUCTIONS.md#20--heisenbergehrenfest-witness)

Run `lake --no-cache build StrongMeasuremanTorusObstruction` from `PriorityBase/CanonicalIdentities` and import `MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E6_Exceptions.TorusHeisenbergEhrenfest`. The dimension-independent implication is available through the usual E6 import. [General obstruction](HeisenbergEhrenfest.lean)

### Clay’s periodic breakdown alternative D

`clay_periodic_breakdown_of_torus_conjecture` takes the node 20 conjecture at one positive viscosity. For every positive viscosity it produces smooth, divergence-free periodic initial data and an admissible force for which there is no global smooth periodic solution. The proof chooses the zero force. At the witness viscosity, `clay_zero_force_of_torus_conjecture` uses the original E6 datum. At another viscosity `ν`, it multiplies that datum by `ν / μ`, where `μ` is the witness viscosity. The existence of the E6 witness remains open. [Lean theorem](ClayPeriodicBreakdown.lean) · [Viscosity rescaling](ClayViscosity.lean)

The endpoint uses the pinned comparator predicates for periodic velocity and pressure. Any candidate solution would preserve the initial velocity’s zero spatial mean. Subtracting the pressure’s cube mean then gives a native solution with the same velocity and spatial pressure gradient, contradicting E6. Both conversions include time zero. [Velocity mean](ClayVelocityMean.lean) · [Pressure normalization](ClayPressure.lean) · [Pinned Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/8bf45ed70d48b2b2a501de9c00b26bfa38c573ee/FormalConjectures/Millenium/NavierStokes.lean#L257-L263) · [Clay problem statement and erratum](https://www.claymath.org/wp-content/uploads/2022/06/navierstokes.pdf)

Build `lake --no-cache build StrongMeasuremanClayEndpoint` from `PriorityBase/CanonicalIdentities`. Import `MAJOR_MAJOR_STRONG_MEASUREMAN_ALL_DIMENSIONS.E6_Exceptions.ClayPeriodicBreakdown`.

[All-dimensions assembly plan](../ASSEMBLY_PLAN.md) · [Seven-endpoint B-Tier index](../../B-Tier-Major-Major/README.md#seven-endpoint-spine) · [Dependency register](../../endpoints/MAJOR_MAJOR_SPINE.json)
