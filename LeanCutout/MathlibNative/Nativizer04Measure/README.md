# Nativizer 04 — measure-space foundation

Batch N04.6. Separate source staging tree extending the pinned 657-module ENNReal cutout with `Mathlib.MeasureTheory.Measure.MeasureSpace` and `Mathlib.MeasureTheory.Measure.Typeclasses.Probability`. The latter root supplies the exact probability-measure setting of the MMSM window receiver. The manifest distinguishes newly copied source from reused modules. Upstream names, proof text and license are retained. The graph is partial until its pending list is empty; non-Mathlib imports remain external. No build configuration, compiler execution, live caller change or evidence promotion is asserted during partial extraction.

## N04.6 — measurable-space checkpoint

At source revision `737a16e8e70bdb9e85f80937a6c472ae2b7df0f1`, all 1,003 copied Mathlib files matched the pinned upstream Git objects. The source graph remains partial (76 unresolved modules), but six measurable-space subroots have complete transitive Mathlib import graphs: Defs, EventuallyMeasurable, Instances, Basic, Constructions and MeasurablyGenerated. See SOURCE_CHECKPOINT_0346.json for the exact graph readback. The 419-module closure of MeasurableSpace.Defs supports the nine local declarations in MeasurableSetCore.lean. An identical copy is in the project native-import namespace and is called by the alternative Nativizer04 window proof. The staging tree is not yet a configured Lake package; the two main measure/probability roots remain open. No native compiler run or verified caller replacement is asserted.

## Closed-subgraph work target

The new isolated package selects exactly 670 distinct Mathlib modules in the
union of the six statically closed subroot graphs. It imports the existing
`MeasurableSetCore` through `Nativizer04MeasureClosed.lean`. The package uses
the ENNReal cutout's locked non-Mathlib dependencies and pinned Lean release.
The remaining 333 staged Mathlib modules are outside the selected union, and
the full-root graph still has 76 unresolved imports. The native work target
is `+Nativizer04MeasureClosed:leanArts`. This configuration is prepared,
not compiler-validated. The historical extraction records are unchanged.
See `COMPILER_SCOPE.json` for the precise scope. Never merge this local
Mathlib provider into a workspace with a second Mathlib provider.
