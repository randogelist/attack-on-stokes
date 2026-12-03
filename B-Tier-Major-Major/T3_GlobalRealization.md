# The selected global trace on the unit torus

These results concern checkpoints 77–90 of ZERGRUSH. Fix positive viscosity, zero external forcing, and smooth real, mean-zero, solenoidal data. The event in SM-T09 is equality of the sampled datum with the readout of an actual global GGH representative.

## What supplies the original trace

[Strong_measureman.txt](Strong_measureman.txt), requires the chosen global space to supply its readout. The finite-window graph in `Spine.Bridges.GraphData` carries a trace and a normalized forcing on a bounded interval. `Spine.M07.RegularRepresentation` admits a graph hit in a specified family of strict charts. `GGH.lean` takes the GGH predicate as an argument. `Spine.Bridges.CH01_DATA` uses an intersection of represented trace events. None of these declarations constructs an element of a separately chosen infinite-horizon GGH space from that intersection.

`StrongMeasureman.Windows.familyRealization` supplies the original readout when the registered space is the compatible family itself. For a separately selected space, `Windows.Realization` requires restrictions, preservation of its readout and a realization map into that very space. Gluing ordinary fronts via `PriorityBase.HorizonAssembly` supplies an ordinary solution. The older `SingularClosure.CriticalRegularSolution` additionally requires a critical-energy inequality from the initial time. Ordinary global regularity alone supplies neither a selected chart nor that extra inequality.

## Bounds for the same solution (86)

For an arbitrary supplied `GlobalSmoothNSE` on the torus, `torus_total_dissipation` gives the exact integral of physical dissipation, and `torus_global_quartic_action` proves that its square is integrable over positive time. Both use the same velocity and initial datum as the supplied classical solution. The latter proof combines the energy identity, a differential upper bound on enstrophy, and a late small-enstrophy time. `torus_global_fourier_quartic_action` specializes the result to the literal Fourier coefficients of that velocity. [Native decay and action](StrongMeasuremanDecay.lean)

`GlobalForcing.glue` takes compatible Bochner L² forcing classes on the integer windows with a common norm bound. It gives a unique forcing class on the whole half-line, with the same bound and equality almost everywhere on every window. The theorem requires actual forcing compatibility and a uniform bound. Identifying the normalized physical convection in every selected graph still requires a coefficient and time-representative comparison. [Native forcing gluing](StrongMeasuremanGlobalForcing.lean)

## Soundness, measurability and the lift gap (88–90)

* **88.** For each readout of the selected model, physical initial classical fronts of all integer durations with that datum imply `Regular3` by maximality of the classical lifetime. The selected model must supply these fronts. [Physical soundness](StrongMeasuremanSelectedTrace.lean)
* **89.** With a standard Borel parameter for the selected witnesses, injectively code the smooth data into a second-countable Hausdorff space. Measurability of the coded trace and the coded draw then gives completed-law measurability of their exact existential equality event. A countable family of standard Borel charts also suffices under the hypotheses in the file. The concrete chart parameter and measurable readout are inputs. [Trace measurability](StrongMeasuremanTraceMeasurability.lean)
* **90.** Once the selected global trace image equals the intersection of the finite images, the regular gap has measure zero exactly when each finite-window regular gap does. `SelectedTrace.admission_inputs` combines this fact with the soundness and measurability results for the same law, readout and sampling map. [Admission inputs](StrongMeasuremanSelectedTrace.lean)

Checkpoints 77–81 and 86–90 stay open. Completion needs an arbitrary-data or almost-sure lift into the selected finite charts with the original trace, agreement of their physical solutions, and either a verified realization into the specified global witness type or a direct almost-sure global lift. The independent fixed-law budget-tail condition is SM-T08.
