# Lean cutout — native source workspace

**Static extraction only.** `!=!` means actual source copied, pinned upstream text matched on readback, and native reference registered. It does not mean Lean verification, complete imports, or theorem closure. This workspace is not part of the active Netcup build. See [MANIFEST.json](MANIFEST.json).

## Periodic T³ Ehrenfest progress

| Scope | Extracted | Total |
| --- | ---: | ---: |
| Original owned Ehrenfest family | 30 | 30 |
| Root's project-module import closure | 231 | 248 |
| Auxiliary modules outside root closure | 5 | 5 |
| Total copied source files | 236 | 253 |

All 236 source files matched pinned source text on readback. 17 root modules remain, including the 1-module current import frontier. 220 copied files are statically closed relative to Mathlib; 16 await further imports. New Lean verification: **0**.

[Dependency-first root import plan](EHRENFEST_T3_IMPORT_PLAN.json). Mathlib remains the pinned external foundation.

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.CoreAlgebra`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ReciprocalThreshold`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReciprocalThreshold.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.SlabDescent`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SlabDescent.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.StoppedScalar`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/StoppedScalar.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.SmallForcingBootstrap`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SmallForcingBootstrap.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.Definitions`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/Definitions.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ReciprocalDrift`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReciprocalDrift.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.StoppedFamily`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/StoppedFamily.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.SlabSupremum`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SlabSupremum.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.CanonicalBarrier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CanonicalBarrier.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.EventualEnstrophyBound`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/EventualEnstrophyBound.lean) | 1 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.DynamicalRoot`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/DynamicalRoot.lean) | 1 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.Root`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/Root.lean) | 1 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.CoefficientError`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoefficientError.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.CrossTransport`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CrossTransport.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ErrorEquation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorEquation.lean) | 2 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ErrorSlabBound`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorSlabBound.lean) | 2 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.FourierL1`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/FourierL1.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ErrorState`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorState.lean) | 2 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.FourierTail`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/FourierTail.lean) | 2 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.PhysicalForcing`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PhysicalForcing.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.PhysicalReferenceTail`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PhysicalReferenceTail.lean) | 2 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ProjectedC1`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ProjectedC1.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ProjectedReferenceEvolution`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ProjectedReferenceEvolution.lean) | 2 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.PressureFourier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PressureFourier.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ReferenceC1Norm`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReferenceC1Norm.lean) | 3 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ReferenceCoefficientEvolution`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReferenceCoefficientEvolution.lean) | 3 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.SmoothSobolevNorm`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SmoothSobolevNorm.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.SmoothReference`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SmoothReference.lean) | 3 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.CanonicalErrorInequality`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CanonicalErrorInequality.lean) | 3 | Pending 1 frontier imports |
| `!=!` | [`SingularClosure.Galerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/Galerkin.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CanonicalGalerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CanonicalGalerkin.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.EnstrophyInequality`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/EnstrophyInequality.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.LocalClassicalUniqueness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean) | 3 | Pending 1 frontier imports |
| `!=!` | [`SingularClosure.GalerkinEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinEnergy.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.InitialFrontAdmission`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/InitialFrontAdmission.lean) | 4 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.PhysicalEnstrophyEvolution`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/PhysicalEnstrophyEvolution.lean) | 4 | Pending 1 frontier imports |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.PhysicalFourier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/PhysicalFourier.lean) | 4 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.PhysicalNonlinear`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/PhysicalNonlinear.lean) | 4 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.PressureUniqueness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/PressureUniqueness.lean) | 4 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Admission`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/Admission.lean) | 4 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalGalerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalGalerkin.lean) | 4 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.EnstrophyAbsorption`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/EnstrophyAbsorption.lean) | 4 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSobolevOperators`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FourierSobolevOperators.lean) | 4 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinAlgebra`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinAlgebra.lean) | 4 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinGlobal`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinGlobal.lean) | 4 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderEstimate`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/HighOrderEstimate.lean) | 5 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InitialFourier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/InitialFourier.lean) | 5 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InitialCutoffBounds`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/InitialCutoffBounds.lean) | 5 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LatticeSobolevSummability`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/LatticeSobolevSummability.lean) | 5 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinInvariant`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinInvariant.lean) | 5 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LerayPressure`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/LerayPressure.lean) | 5 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothDatumSobolev`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SmoothDatumSobolev.lean) | 5 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicSobolev`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PeriodicSobolev.lean) | 5 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalProjection`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PhysicalProjection.lean) | 5 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothFourierLaplacian`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SmoothFourierLaplacian.lean) | 5 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Contracts`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/Contracts.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SixChannels`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SixChannels.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalChannels`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PhysicalChannels.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalEnstrophy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PhysicalEnstrophy.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierIntegral`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FourierIntegral.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalParseval`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PhysicalParseval.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FiniteParseval`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FiniteParseval.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinEnergyIntegral`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinEnergyIntegral.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PhysicalEnergy.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicPoincare`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PeriodicPoincare.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicCover`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PeriodicCover.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FiniteHessian`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FiniteHessian.lean) | 6 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicNonlinear`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PeriodicNonlinear.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalBilinear`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PhysicalBilinear.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.TorusSobolev`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/TorusSobolev.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.TorusGalerkinSobolev`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/TorusGalerkinSobolev.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSpaces`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSpaces.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HilbertChannels`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/HilbertChannels.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevL2Realization`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevL2Realization.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierTransport`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FourierTransport.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinReality`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinReality.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierPressure`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FourierPressure.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierDecay`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FourierDecay.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSeriesCalculus`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FourierSeriesCalculus.lean) | 7 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevSmoothRealization`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevSmoothRealization.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierProduct`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FourierProduct.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSmoothParseval`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSmoothParseval.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalFourierInterpolation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalEnergy.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSpacesCutoff`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSpacesCutoff.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LerayL2Contraction`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/LerayL2Contraction.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalNegativeEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalNegativeEnergy.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalHolder`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalHolder.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevAnalytic`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSobolevAnalytic.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevSpectral`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSobolevSpectral.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevDual`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSobolevDual.lean) | 8 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevInterpolation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSobolevInterpolation.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevMass`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSobolevMass.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalComplexSobolev`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalComplexSobolev.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevVector`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSobolevVector.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolev`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSobolev.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalNegativeTransport`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalNegativeTransport.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.DissipativeODE`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/DissipativeODE.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinExistence`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinExistence.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinTimeDerivative`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinTimeDerivative.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.ConvectionBound`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/ConvectionBound.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Ax6ExactBudget`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/Ax6ExactBudget.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CubicBudget`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CubicBudget.lean) | 9 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongAccumulation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/StrongAccumulation.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongTimeBounds`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/StrongTimeBounds.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinCoefficientCompactness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinCoefficientCompactness.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CountableCompactExtraction`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CountableCompactExtraction.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimit`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalLimit.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalGalerkinTrajectory`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalGalerkinTrajectory.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalInitialEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalInitialEnergy.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LinearBudget`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/LinearBudget.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalInvariant`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalInvariant.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalDissipation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalDissipation.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmallDataAX6`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SmallDataAX6.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalNonlinear`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalNonlinear.lean) | 10 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmallDataAX6Closure`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SmallDataAX6Closure.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTimeDerivative`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalTimeDerivative.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSpacesEmbedding`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSpacesEmbedding.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitTail`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalLimitTail.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevTrajectoryCalculus`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevTrajectoryCalculus.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevTimeModulus`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevTimeModulus.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.UniformStrongBounds`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/UniformStrongBounds.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongSobolevRealization`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/StrongSobolevRealization.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevArzelaAscoli`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevArzelaAscoli.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevFourierConstraints`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevFourierConstraints.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitUniform`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalLimitUniform.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevInterpolation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevInterpolation.lean) | 11 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevTimeL2Compactness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevTimeL2Compactness.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitTimeL2`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalLimitTimeL2.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitGlobal`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalLimitGlobal.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalUniformBounds`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalUniformBounds.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitFatou`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalLimitFatou.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTrace`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalTrace.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceBand`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalTraceBand.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceFourier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalTraceFourier.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceTail`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalTraceTail.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceAnnulus`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalTraceAnnulus.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceLimit`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalTraceLimit.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceStrong`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalTraceStrong.lean) | 12 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTracePrimitive`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalTracePrimitive.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongCoefficientContracts`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/StrongCoefficientContracts.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CoordinateAverage`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CoordinateAverage.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CoordinateAverageOrthogonal`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CoordinateAverageOrthogonal.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicFourierRealization`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PeriodicFourierRealization.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevLimitInitial`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevLimitInitial.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierLimitEquation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FourierLimitEquation.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitEquation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalLimitEquation.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceGalerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalTraceGalerkin.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitRepresentatives`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalLimitRepresentatives.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalQuantitative`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalQuantitative.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevScaleTimeSmooth`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevScaleTimeSmooth.lean) | 13 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveTimeSmooth`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalPositiveTimeSmooth.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevLimitBounds`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevLimitBounds.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothEvaluation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SmoothEvaluation.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderProduct`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/HighOrderProduct.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderGalerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/HighOrderGalerkin.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderAccumulation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/HighOrderAccumulation.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderRhs`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/HighOrderRhs.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderTimeModulus`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/HighOrderTimeModulus.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevCoefficientCalculus`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevCoefficientCalculus.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CanonicalRhsSobolev`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CanonicalRhsSobolev.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalTimeDerivative`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PhysicalTimeDerivative.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InfiniteFourierPressure`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/InfiniteFourierPressure.lean) | 14 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevSpacetimeSmooth`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevSpacetimeSmooth.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InfiniteScalarProduct`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/InfiniteScalarProduct.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSobolevProduct`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FourierSobolevProduct.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSobolevRhs`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/FourierSobolevRhs.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevPressure`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SobolevPressure.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveSpacetime`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalPositiveSpacetime.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositivePressure`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalPositivePressure.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositivePhysical`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalPositivePhysical.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CoordinateAverageCalculus`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CoordinateAverageCalculus.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothSixChannels`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SmoothSixChannels.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothSixProjectionAlgebra`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SmoothSixProjectionAlgebra.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothSixOrthogonal`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SmoothSixOrthogonal.lean) | 15 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothSixEnstrophy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/SmoothSixEnstrophy.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicFourierInjective`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PeriodicFourierInjective.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalNSEIdentity`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/PhysicalNSEIdentity.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveFlow`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalPositiveFlow.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPhysicalQuantitative`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalPhysicalQuantitative.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRegularityContracts`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalRegularityContracts.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSmoothEnergyNorm`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSmoothEnergyNorm.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalWeakMomentum`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalWeakMomentum.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPeriodicIBP`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalPeriodicIBP.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalWeakGradient`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalWeakGradient.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPhysicalH1`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalPhysicalH1.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRoughTransport`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalRoughTransport.lean) | 16 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSmoothCancellation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSmoothCancellation.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalH1Algebra`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalH1Algebra.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalYoung`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalYoung.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRoughHolder`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalRoughHolder.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSerrinEstimate`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSerrinEstimate.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalGradientEnergyBound`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalGradientEnergyBound.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSpatialNormMeasurable`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSpatialNormMeasurable.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPhysicalLpZero`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalPhysicalLpZero.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSerrinTime`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSerrinTime.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalCubeL2`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalCubeL2.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalInitialPhysicalFourier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalInitialPhysicalFourier.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalUniqueness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalUniqueness.lean) | 17 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLerayHopf`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalLerayHopf.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.FourierEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/FourierEnergy.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Semantics`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/Semantics.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.MeanPreservation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/MeanPreservation.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.SpatialAdmission`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/SpatialAdmission.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.PhysicalFourierL2`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/PhysicalFourierL2.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.PhysicalH1Admission`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/PhysicalH1Admission.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.FourierBudget`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/FourierBudget.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSmoothEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSmoothEnergy.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.LocalFront`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/LocalFront.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.HomogeneousBudget`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/HomogeneousBudget.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.RootContract`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/RootContract.lean) | 18 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.FiniteCapGluing`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/FiniteCapGluing.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.CompactCylinderSerrin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/CompactCylinderSerrin.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyGalerkinCompactness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyGalerkinCompactness.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyTimeCompactness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyTimeCompactness.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.LHExistence`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/LHExistence.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyLimitCompatibility`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyLimitCompatibility.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyDatumApproximation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyDatumApproximation.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.InitialCoefficients`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/Endpoints/InitialCoefficients.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyWeakContinuity`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyWeakContinuity.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyH1Realization`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyH1Realization.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyGlobalPhysical`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyGlobalPhysical.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyPeriodicRepresentative`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyPeriodicRepresentative.lean) | 19 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyPhysicalContinuity`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyPhysicalContinuity.lean) | 20 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.WeakH0Limit`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/Endpoints/WeakH0Limit.lean) | 20 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalClassicalWeakMomentum`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalClassicalWeakMomentum.lean) | 20 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyFiniteWeakPairing`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyFiniteWeakPairing.lean) | 20 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.FiniteTimeTest`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/Endpoints/FiniteTimeTest.lean) | 20 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyTestDecay`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyTestDecay.lean) | 20 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.TestProjection`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/Endpoints/TestProjection.lean) | 20 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyGlobalCoefficient`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyGlobalCoefficient.lean) | 20 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyGlobalLimit`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyGlobalLimit.lean) | 20 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyTransportContinuity`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyTransportContinuity.lean) | 20 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.PhysicalMomentum`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/Endpoints/PhysicalMomentum.lean) | 20 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyLimitEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyLimitEnergy.lean) | 20 | Static closure relative to Mathlib |

## Current unresolved root import frontier

- `MethbokeAddon.WeakFouriermanB.LocalFrontIdentification`

## Source roots and reference policy

Keep revision snapshots isolated. Use both `Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material` and its `_vendor` source root in a later authorized integration. Native `active_reference` fields supersede upstream paths for working lookup, but provenance and historical evidence remain intact. Each direct import is native, pinned external Mathlib, or explicitly pending. No root buildability or new Lean verification is asserted. The active `Spine/`, frozen root, Netcup request, dependency lock, provider pin and historical evidence remain unchanged.
