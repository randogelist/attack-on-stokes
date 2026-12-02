# Lean bridge endpoints

The [17 M01–M09 implementation briefs](../../../../../../Spine/bridges/README.md) each have a corresponding Lean module, B01 through B17. Their declarations use the namespace `AttackOnStokes.Bridges`.

Each of the 69 public dossier modules defines a `Context`, one proposition for each numbered step, and a `conclusion`. Together they expose 205 step propositions. The modules import their direct prerequisites from the 15-stage schedule. The [aggregate module](../Bridges.lean) imports the whole set. The [dossier index](../../../../../../endpoints/subspines/README.md) links each mathematical argument to its source.

| What to open | What it provides |
| --- | --- |
| [B05](B05.lean) | The finite shifted Gram equation, the maximizing coefficient and the transfer of a supplied correction’s score to the normal mass. |
| [B09](B09.lean) | The unique-hit conclusion for one datum, with a proof body using the existing finite-horizon closure theorem. |
| [B17](B17.lean) | The open all-smooth-data witness target, with distinct contracts in dimension two and dimensions three and higher. |
| [M4.3](M4_3.lean) | The bounded-witness estimate, convergence to a graph hit for the limiting datum, and the same-datum readout obligations. |
| [M2.1–M2.3 native adapter](NativeRetraction.lean) | Candidate proofs for quotient readout, idempotence and the fixed set, and the injectivity–coverage equivalence. The inputs are a quotient equivalence and the existing [datum retraction](../../../../../../Spine/M09/RegularRetraction.lean). |
| [D3-QFB](D3_QFB.lean) | The unit-torus conclusion records the weak path and its own restart time. The separate `fullTarget` records the tail theorem needed on another domain. |
| [M9.8](M9_8.lean) | The conclusion identifies the horizontal and vertical collar forces. The open `fullTarget` asks for a correction preserving the singular core with admissible terminal force and target competitor exclusion. |

## Using a declaration

For M4.3, `AttackOnStokes.Bridges.M4_3.conclusion ctx` is the type of the proof to construct. Supply the actual datum and trajectory spaces, graph, heat map, response bound, trace and readout predicates in `ctx`. Establish the dossier hypotheses for that same realization. Then prove the step propositions and the conclusion for it. A context supplies parameters and operations. Constructing it alone establishes no estimate.

The proposition bodies express the registered formulas at the level of their parameters. Several predicates still require physical definitions or adapters, including the relative-energy competitor class in [M9.6](M9_6.lean). That module and [D1-TRANSFER](D1_TRANSFER.lean), D3-QFB and M9.8 reserve `fullTarget` for the additional mathematical obligation. The dossier gives the precise domain and hypotheses for each.

## Build target

The optional Lake library is `BridgeEndpoints` in [the pinned Spine package](../../../lakefile.toml). From that package directory, the later build command for an assigned Leaner worker is:

```sh
lake build BridgeEndpoints
```

These sources were prepared without running Lean or Lake. The M2 adapter proofs and the proof bodies in B05 and B09 also await elaboration. A successful build of proposition definitions checks their types. Each remaining mathematical claim needs a proof at its intended native context.
