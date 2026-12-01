# Lean cutout — native source workspace

**Static extraction only.** This is an additive source layer for indexed GGH endpoints. It is not part of the active Netcup build and is not a verified theorem package. Original source identities, current working paths and direct import links are retained in [MANIFEST.json](MANIFEST.json). Every copied source file has been compared with its pinned upstream source by direct retrieved-text equality, without hashing.

## Periodic T³ Ehrenfest progress

| Scope | Extracted | Total |
| --- | ---: | ---: |
| Original owned Ehrenfest family | 30 | 30 |
| Root's project-module import closure (upstream inventory) | 51 | 248 |
| Auxiliary modules outside root import closure | 5 | 5 |
| Total copied source files | 56 | 253 |

The full root inventory is now tracked in [EHRENFEST_T3_IMPORT_PLAN.json](EHRENFEST_T3_IMPORT_PLAN.json). Its 197 remaining project modules are distinct from the current 31-module import frontier. The inventory is the historical upstream closure manifest, not an independently verified build. All copied root-member import lists and paths were checked against that inventory. Future batches should follow its dependency-first order. The pinned Mathlib dependency remains external.

5 copied files are statically closed relative to Mathlib; 51 still await further non-Mathlib imports. New Lean verification: **0**.

| Local source | Batch | Static import status |
| --- | ---: | --- |
| [`MethbokeAddon.EhrenfestObstruction.CoreAlgebra`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean) | 1 | Static closure relative to Mathlib |
| [`MethbokeAddon.EhrenfestObstruction.ReciprocalThreshold`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReciprocalThreshold.lean) | 1 | Static closure relative to Mathlib |
| [`MethbokeAddon.EhrenfestObstruction.SlabDescent`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SlabDescent.lean) | 1 | Static closure relative to Mathlib |
| [`MethbokeAddon.EhrenfestObstruction.StoppedScalar`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/StoppedScalar.lean) | 1 | Static closure relative to Mathlib |
| [`MethbokeAddon.EhrenfestObstruction.SmallForcingBootstrap`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SmallForcingBootstrap.lean) | 1 | Static closure relative to Mathlib |
| [`MethbokeAddon.EhrenfestObstruction.Definitions`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/Definitions.lean) | 1 | Pending 7 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ReciprocalDrift`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReciprocalDrift.lean) | 1 | Pending 7 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.StoppedFamily`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/StoppedFamily.lean) | 1 | Pending 7 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.SlabSupremum`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SlabSupremum.lean) | 1 | Pending 7 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.CanonicalBarrier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CanonicalBarrier.lean) | 1 | Pending 7 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.EventualEnstrophyBound`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/EventualEnstrophyBound.lean) | 1 | Pending 29 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.DynamicalRoot`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/DynamicalRoot.lean) | 1 | Pending 31 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.Root`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/Root.lean) | 1 | Pending 31 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.CoefficientError`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoefficientError.lean) | 2 | Pending 2 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.CrossTransport`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CrossTransport.lean) | 2 | Pending 12 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ErrorEquation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorEquation.lean) | 2 | Pending 20 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ErrorSlabBound`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorSlabBound.lean) | 2 | Pending 20 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.FourierL1`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/FourierL1.lean) | 2 | Pending 3 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ErrorState`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorState.lean) | 2 | Pending 10 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.FourierTail`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/FourierTail.lean) | 2 | Pending 14 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.PhysicalForcing`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PhysicalForcing.lean) | 2 | Pending 12 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.PhysicalReferenceTail`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PhysicalReferenceTail.lean) | 2 | Pending 24 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ProjectedC1`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ProjectedC1.lean) | 2 | Pending 6 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ProjectedReferenceEvolution`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ProjectedReferenceEvolution.lean) | 2 | Pending 16 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.PressureFourier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PressureFourier.lean) | 2 | Pending 5 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ReferenceC1Norm`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReferenceC1Norm.lean) | 3 | Pending 16 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ReferenceCoefficientEvolution`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReferenceCoefficientEvolution.lean) | 3 | Pending 9 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.SmoothSobolevNorm`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SmoothSobolevNorm.lean) | 3 | Pending 2 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.SmoothReference`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SmoothReference.lean) | 3 | Pending 14 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.CanonicalErrorInequality`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CanonicalErrorInequality.lean) | 3 | Pending 29 frontier imports |
| [`SingularClosure.Galerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/Galerkin.lean) | 3 | Pending 2 frontier imports |
| [`SingularClosure.CanonicalGalerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CanonicalGalerkin.lean) | 3 | Pending 7 frontier imports |
| [`SingularClosure.EnstrophyInequality`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/EnstrophyInequality.lean) | 3 | Pending 2 frontier imports |
| [`MethbokeAddon.WeakFouriermanB.LocalClassicalUniqueness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean) | 3 | Pending 8 frontier imports |
| [`SingularClosure.GalerkinEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinEnergy.lean) | 3 | Pending 2 frontier imports |
| [`MethbokeAddon.WeakFouriermanB.InitialFrontAdmission`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/InitialFrontAdmission.lean) | 4 | Pending 3 frontier imports |
| [`MethbokeAddon.WeakFouriermanB.PhysicalEnstrophyEvolution`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/PhysicalEnstrophyEvolution.lean) | 4 | Pending 7 frontier imports |
| [`MethbokeAddon.WeakFouriermanB.PhysicalFourier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/PhysicalFourier.lean) | 4 | Pending 6 frontier imports |
| [`MethbokeAddon.WeakFouriermanB.PhysicalNonlinear`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/PhysicalNonlinear.lean) | 4 | Pending 4 frontier imports |
| [`MethbokeAddon.WeakFouriermanB.PressureUniqueness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/PressureUniqueness.lean) | 4 | Pending 5 frontier imports |
| [`SingularClosure.Admission`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/Admission.lean) | 4 | Pending 2 frontier imports |
| [`SingularClosure.CriticalGalerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalGalerkin.lean) | 4 | Pending 8 frontier imports |
| [`SingularClosure.EnstrophyAbsorption`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/EnstrophyAbsorption.lean) | 4 | Pending 2 frontier imports |
| [`SingularClosure.FourierSobolevOperators`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FourierSobolevOperators.lean) | 4 | Pending 2 frontier imports |
| [`SingularClosure.GalerkinAlgebra`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinAlgebra.lean) | 4 | Pending 2 frontier imports |
| [`SingularClosure.GalerkinGlobal`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinGlobal.lean) | 4 | Pending 7 frontier imports |
| [`SingularClosure.HighOrderEstimate`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/HighOrderEstimate.lean) | 5 | Pending 2 frontier imports |
| [`SingularClosure.InitialFourier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/InitialFourier.lean) | 5 | Pending 2 frontier imports |
| [`SingularClosure.InitialCutoffBounds`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/InitialCutoffBounds.lean) | 5 | Pending 3 frontier imports |
| [`SingularClosure.LatticeSobolevSummability`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/LatticeSobolevSummability.lean) | 5 | Pending 1 frontier imports |
| [`SingularClosure.GalerkinInvariant`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinInvariant.lean) | 5 | Pending 4 frontier imports |
| [`SingularClosure.LerayPressure`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/LerayPressure.lean) | 5 | Pending 2 frontier imports |
| [`SingularClosure.SmoothDatumSobolev`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SmoothDatumSobolev.lean) | 5 | Pending 2 frontier imports |
| [`SingularClosure.PeriodicSobolev`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PeriodicSobolev.lean) | 5 | Pending 2 frontier imports |
| [`SingularClosure.PhysicalProjection`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PhysicalProjection.lean) | 5 | Pending 1 frontier imports |
| [`SingularClosure.SmoothFourierLaplacian`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SmoothFourierLaplacian.lean) | 5 | Pending 3 frontier imports |

## Current unresolved root import frontier

- `MethbokeAddon.WeakFouriermanB.CompactCylinderSerrin`
- `MethbokeAddon.WeakFouriermanB.FiniteCapGluing`
- `MethbokeAddon.WeakFouriermanB.HomogeneousBudget`
- `MethbokeAddon.WeakFouriermanB.LocalFrontIdentification`
- `QuasiFeffermanB.PhysicalH1Admission`
- `SingularClosure.Contracts`
- `SingularClosure.CoordinateAverageOrthogonal`
- `SingularClosure.CriticalInitialPhysicalFourier`
- `SingularClosure.CriticalSerrinTime`
- `SingularClosure.CriticalSmoothParseval`
- `SingularClosure.DissipativeODE`
- `SingularClosure.FiniteHessian`
- `SingularClosure.FiniteParseval`
- `SingularClosure.FourierDecay`
- `SingularClosure.FourierIntegral`
- `SingularClosure.GalerkinExistence`
- `SingularClosure.GalerkinReality`
- `SingularClosure.HighOrderGalerkin`
- `SingularClosure.HighOrderProduct`
- `SingularClosure.LerayL2Contraction`
- `SingularClosure.PeriodicCover`
- `SingularClosure.PeriodicFourierInjective`
- `SingularClosure.PeriodicNonlinear`
- `SingularClosure.PeriodicPoincare`
- `SingularClosure.PhysicalBilinear`
- `SingularClosure.PhysicalChannels`
- `SingularClosure.SixChannels`
- `SingularClosure.SmoothSixEnstrophy`
- `SingularClosure.SobolevSmoothRealization`
- `SingularClosure.TorusGalerkinSobolev`
- `SingularClosure.TorusSobolev`

## Source roots and reference policy

Keep revision snapshots isolated. For this snapshot preserve both `Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material` (owned modules) and its `_vendor` source root (vendor modules). This is a future integration requirement, not a configured active build. Native `active_reference` fields supersede pinned upstream paths for working lookup; original source identity and historical evidence remain intact. Each copied module's direct imports now resolve to native source, pinned external Mathlib, or an explicit missing import. No cutout root is claimed buildable or Lean verified. The active `Spine/`, frozen root, Netcup request, dependency lock, provider pin and historical evidence remain unchanged.
