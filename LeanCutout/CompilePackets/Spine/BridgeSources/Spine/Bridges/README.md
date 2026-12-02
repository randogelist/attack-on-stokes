# Lean bridge endpoints

The [17 M01–M09 implementation briefs](../../../../../../Spine/bridges/README.md) each have a corresponding Lean module, B01 through B17. Their declarations use the namespace `AttackOnStokes.Bridges`.

Each of the 69 public dossier modules defines a `Context`, one proposition for each numbered step, and a `conclusion`. Together they expose 205 step propositions. The modules import their direct prerequisites from the 15-stage schedule. The [aggregate module](../Bridges.lean) imports the whole set. The [dossier index](../../../../../../endpoints/subspines/README.md) links each mathematical argument to its source.

| What to open | What it provides |
| --- | --- |
| [B05](B05.lean) | Candidate proof of the unique finite optimizer and the exact loss at every other coefficient. The ambient resolvent is needed only for the normal-mass bound. |
| [B04](B04.lean) | The four Moore–Penrose equations tie each inverse to its operator. The kernel projection is specified by its range and orthogonality. |
| [B09](B09.lean) | Conditional unique-hit assembly for one datum and for all data when each datum has its own certified orbit and library. |
| [B10](B10.lean) and [B16](B16.lean) | Candidate gluing proofs for cofinal horizons and for a prefix and tail with a genuine overlap. Velocity and normalized pressure are carried by the same pair. |
| [B12](B12.lean) and [B13](B13.lean) | Candidate proofs for the norm-bounded strict correction and closed-budget readout under the respective physical inputs. |
| [B17](B17.lean) | The open all-smooth-data witness target, with distinct contracts in dimension two and dimensions three and higher. |
| [M4.3](M4_3.lean) | Candidate proof that the layer estimate, completeness and continuity give a unique limiting hit inside the same norm bound. |
| [M2.1–M2.3 native adapter](NativeRetraction.lean) | Candidate proofs for quotient readout, idempotence and the fixed set, and the injectivity–coverage equivalence. The inputs are a quotient equivalence and the existing [datum retraction](../../../../../../Spine/M09/RegularRetraction.lean). |
| [EH03](EH03.lean) | The observable charge is computed from its numerator and the trajectory norm. A two-sided numerator bound gives the equivalence between charge decay and escape in graph norm. |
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

These sources were prepared without running Lean or Lake. The proof bodies in this directory await elaboration with the pinned toolchain. A successful build of proposition definitions checks their types. Each remaining mathematical claim needs a proof at its intended native context.
