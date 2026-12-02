# Lean cutout — native source workspace

**Current extraction status:** [Import coverage and totals](CURRENT_EXTRACTION.md) · [JSON](CURRENT_EXTRACTION.json) · [Batch 48 queue](REMAINING_EXTRACTION.md) · [Ten unpacked historical Lean packages](HISTORICAL_PACKAGES.md)

[Native declaration checks for AHVRPNT, periodic FDSN, ten historical packages and five bridge declarations](CompilePackets/README.md)

**Static extraction only.** `!=!` means actual source copied, pinned upstream text matched on readback, and native reference registered. It does not mean Lean verification, complete imports, or theorem closure. Proof verification requires a separate, authorized build and theorem-level audit at the exact source revision. See [MANIFEST.json](MANIFEST.json).

## Periodic T³ Ehrenfest progress

| Scope | Extracted | Total |
| --- | ---: | ---: |
| Original owned Ehrenfest family | 30 | 30 |
| Root's project-module import closure | 248 | 248 |
| Auxiliary modules outside root closure | 5 | 5 |
| Total copied source files | 253 | 253 |

**Root source extraction complete (`!=!`).** All 253 source files matched pinned source text on readback. All 248 reachable project modules match the pinned inventory; all 253 copied files are statically import-closed relative to Mathlib. New Lean verification: **0**. This is not a build pass or theorem certification.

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
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.EventualEnstrophyBound`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/EventualEnstrophyBound.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.DynamicalRoot`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/DynamicalRoot.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.Root`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/Root.lean) | 1 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.CoefficientError`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoefficientError.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.CrossTransport`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CrossTransport.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ErrorEquation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorEquation.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ErrorSlabBound`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorSlabBound.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.FourierL1`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/FourierL1.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ErrorState`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorState.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.FourierTail`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/FourierTail.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.PhysicalForcing`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PhysicalForcing.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.PhysicalReferenceTail`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PhysicalReferenceTail.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ProjectedC1`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ProjectedC1.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ProjectedReferenceEvolution`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ProjectedReferenceEvolution.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.PressureFourier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PressureFourier.lean) | 2 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ReferenceC1Norm`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReferenceC1Norm.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.ReferenceCoefficientEvolution`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReferenceCoefficientEvolution.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.SmoothSobolevNorm`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SmoothSobolevNorm.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.SmoothReference`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SmoothReference.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.EhrenfestObstruction.CanonicalErrorInequality`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CanonicalErrorInequality.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Galerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/Galerkin.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CanonicalGalerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CanonicalGalerkin.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.EnstrophyInequality`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/EnstrophyInequality.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.LocalClassicalUniqueness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinEnergy.lean) | 3 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.InitialFrontAdmission`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/InitialFrontAdmission.lean) | 4 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.PhysicalEnstrophyEvolution`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/PhysicalEnstrophyEvolution.lean) | 4 | Static closure relative to Mathlib |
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
| `!=!` | [`QuasiFeffermanB.Endpoints.LimitEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/Endpoints/LimitEnergy.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyPhysicalTrace`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/EnergyPhysicalTrace.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.LerayHopfExistence`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/QuasiFeffermanB/Endpoints/LerayHopfExistence.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRelativeEnergyIntegrable`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalRelativeEnergyIntegrable.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.SmoothDatum`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/SmoothDatum.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.FiniteFrontTest`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/FiniteFrontTest.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRelativeEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalRelativeEnergy.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRelativeNonlinear`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalRelativeNonlinear.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRelativeEnergyTransport`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalRelativeEnergyTransport.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSmoothLpContinuity`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSmoothLpContinuity.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalAdmissibleTimes`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalAdmissibleTimes.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLocalUniqueness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalLocalUniqueness.lean) | 21 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSerrinUniqueness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CriticalSerrinUniqueness.lean) | 22 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.FiniteWindowCrossIdentity`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/FiniteWindowCrossIdentity.lean) | 22 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.FiniteWindowRelativeEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/FiniteWindowRelativeEnergy.lean) | 22 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.FiniteWindowSerrinComparison`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/FiniteWindowSerrinComparison.lean) | 22 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.WeakFouriermanB.LocalFrontIdentification`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/LocalFrontIdentification.lean) | 22 | Static closure relative to Mathlib |

## CH01 — pinned critical H1/2 source (batch 23)

**9/9 indexed CH01 source identities extracted (`!=!`).** Separate Methboke revision `572fd9ee69a6b641f435cbfb2ef74e034809c583`; no cross-revision equivalence is assumed. The original Ehrenfest 253/253 inventory remains unchanged. At completion of batch 23: 262 files; 253 statically import-closed relative to Mathlib, with 24 distinct missing direct imports for the new slice. Current revision-wide frontier is updated below. New Lean verification: 0.

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`SingularClosure.CriticalGlobalEnergyClass`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalGlobalEnergyClass.lean) | 23 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalNonlinear`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalNonlinear.lean) | 23 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalPositiveFlow`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveFlow.lean) | 23 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalRegularityContracts`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalRegularityContracts.lean) | 23 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalSobolev`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSobolev.lean) | 23 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalSpaces`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean) | 23 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalUniformBounds`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalUniformBounds.lean) | 23 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL.lean) | 23 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.SmallDataRoot`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmallDataRoot.lean) | 23 | Pending non-Mathlib imports |

The native source root is `Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor`. The [manifest](MANIFEST.json) records the exact source identities, full-text readback and separate revision import frontier. Historical theorem audit references are preserved; CH01 native GGH inclusion is not established by this extraction.

## Critical-space continuation (batch 24)

**14/14 remaining indexed SingularClosure sources at `572fd9e` extracted (`!=!`).** All 23 indexed SingularClosure identities at that exact revision are now present. Overall extraction: **276 files**, with **253** statically import-closed relative to pinned Mathlib. The separate critical revision has 23 files, 0 statically import-closed, and 38 distinct missing direct non-Mathlib imports. No cross-revision alias is asserted.

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`SingularClosure.CriticalFourierInterpolation`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalFourierInterpolation.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalNegativeEnergy`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalNegativeEnergy.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalNegativeTransport`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalNegativeTransport.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalPeriodicIBP`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPeriodicIBP.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalPositiveSpacetime`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveSpacetime.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalSmoothCancellation`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSmoothCancellation.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalSmoothEnergy`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSmoothEnergy.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalSpacesCutoff`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpacesCutoff.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalSpacesEmbedding`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpacesEmbedding.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalTimeDerivative`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTimeDerivative.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.CriticalTracePrimitive`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTracePrimitive.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.FourierTransport`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FourierTransport.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.InfiniteFourierPressure`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/InfiniteFourierPressure.lean) | 24 | Pending non-Mathlib imports |
| `!=!` | [`SingularClosure.SobolevFourierConstraints`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SobolevFourierConstraints.lean) | 24 | Pending non-Mathlib imports |

The [manifest](MANIFEST.json) carries the current separate revision frontier and exact source provenance. The original Ehrenfest root inventory remains complete; no new Lean verification.

## QFB — pinned Methlib sources (batch 25)

**10/10 indexed Methlib QFB source identities extracted (`!=!`).** Overall extraction: **286 files**, with **253** statically import-closed relative to pinned Mathlib. The revisions remain isolated. The original periodic Ehrenfest root inventory remains complete.

| Cutout | Local source | Upstream revision | Static import status |
| --- | --- | --- | --- |
| `!=!` | [`QUASI_FEFFERMAN_B`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QUASI_FEFFERMAN_B.lean) | `96033dd` | Pending non-Mathlib imports |
| `!=!` | [`QuasiFeffermanB.Cutoff`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean) | `96033dd` | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EndpointRestart`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EndpointRestart.lean) | `96033dd` | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.Root`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/Root.lean) | `f70d495` | Pending non-Mathlib imports |
| `!=!` | [`QuasiFeffermanB.EnergyPhysicalTrace`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean) | `96033dd` | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.ExactAdmission`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean) | `96033dd` | Pending non-Mathlib imports |
| `!=!` | [`QuasiFeffermanB.FourierEnergy`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean) | `96033dd` | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.RootContract`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean) | `f70d495` | Pending non-Mathlib imports |
| `!=!` | [`QuasiFeffermanB.Semantics`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean) | `f70d495` | Pending non-Mathlib imports |
| `!=!` | [`QuasiFeffermanB.TailRegularity`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean) | `96033dd` | Static closure relative to Mathlib |

- `96033dd`: 7 extracted files, 19 distinct missing direct non-Mathlib imports.
- `f70d495`: 3 extracted files, 5 distinct missing direct non-Mathlib imports.

No dependency equivalence is inferred across revisions or repositories. Historical exact theorem evidence remains external; no new Lean verification, and no new QFB regularity claim.

## FDSN and forced NSE seed sources (batch 26)

**12/12 indexed FDSN and external forced-seed source identities extracted (`!=!`).** Overall extraction: **298 files**, with **255** statically import-closed relative to pinned Mathlib. Exact revision separation is preserved; none of these cutouts asserts a new singular-seed existence theorem or a dimensional lift.

| Cutout | Local source | Upstream revision | Static import status |
| --- | --- | --- | --- |
| `!=!` | [`NavierStokes.PeriodicPaperTheorem`](NavierStokesAndEuler/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/PeriodicPaperTheorem.lean) | `f9e8bc5` | Pending non-Mathlib imports |
| `!=!` | [`NavierStokes.R3.Theorem`](NavierStokesAndEuler/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes/R3/Theorem.lean) | `f9e8bc5` | Pending non-Mathlib imports |
| `!=!` | [`MethbokeAddon.FDSN.FamilyRealization`](Methboke/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/FamilyRealization.lean) | `87ab6b4` | Pending non-Mathlib imports |
| `!=!` | [`MethbokeAddon.FDSN.FamilyRealization`](Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/FamilyRealization.lean) | `fb78468` | Pending non-Mathlib imports |
| `!=!` | [`MethbokeAddon.FDSN.Main`](Methboke/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/Main.lean) | `87ab6b4` | Pending non-Mathlib imports |
| `!=!` | [`MethbokeAddon.FDSN.Main`](Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/Main.lean) | `fb78468` | Pending non-Mathlib imports |
| `!=!` | [`MethbokeAddon.FDSN.ModalEnergy`](Methboke/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ModalEnergy.lean) | `87ab6b4` | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.FDSN.ResidualForce`](Methboke/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/ResidualForce.lean) | `87ab6b4` | Pending non-Mathlib imports |
| `!=!` | [`MethbokeAddon.FDSN.ResidualForce`](Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSN/ResidualForce.lean) | `fb78468` | Pending non-Mathlib imports |
| `!=!` | [`MethbokeAddon.FDSN.TimeBump`](Methboke/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef/Material/MethbokeAddon/FDSN/TimeBump.lean) | `87ab6b4` | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.FDSNR3.Main`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Main.lean) | `572fd9e` | Pending non-Mathlib imports |
| `!=!` | [`MethbokeAddon.FDSNR3.Main`](Methboke/fb78468d9a9e3b6586b06b3461d485a4127a37e3/Material/MethbokeAddon/FDSNR3/Main.lean) | `fb78468` | Pending non-Mathlib imports |

- `f9e8bc5`: 2 total extracted files at that revision, 0 statically import-closed, 10 distinct missing direct non-Mathlib imports.
- `87ab6b4`: 5 total extracted files at that revision, 2 statically import-closed, 9 distinct missing direct non-Mathlib imports.
- `fb78468`: 4 total extracted files at that revision, 0 statically import-closed, 16 distinct missing direct non-Mathlib imports.
- `572fd9e`: 62 total extracted files at that revision (61 SingularClosure, 1 FDSNR3), 1 statically import-closed, 57 distinct missing direct non-Mathlib imports (51 SingularClosure, 6 FDSNR3).

The external project's [original license](NavierStokesAndEuler/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/LICENSE) is preserved and readback matched. The six distinct direct Mathlib module paths in the two standalone historical FDSN files were located at the pinned Mathlib revision. No Lean compilation or kernel audit was performed.

## Five small indexed source queues (batch 27)

**12/12 indexed source identities extracted (`!=!`).** HVR, AHVRPNT, QQRH, ISING_CRITICALITY and Mathbook have no indexed source identities remaining. Overall extraction: **310 files**, with **259** statically import-closed relative to pinned Mathlib. Source queue completion is not theorem closure.

| Cutout | Local source | Upstream revision | Static import status |
| --- | --- | --- | --- |
| `!=!` | [`AHVRPrimeArithmetic`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeArithmetic.lean) | `03d04ea` | Pending non-Mathlib imports |
| `!=!` | [`AHVRPrimeBoundary`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeBoundary.lean) | `03d04ea` | Pending non-Mathlib imports |
| `!=!` | [`AHVRPrimeMoments`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeMoments.lean) | `03d04ea` | Pending non-Mathlib imports |
| `!=!` | [`Derivations.BKQR.DefectGramSquare`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/Derivations/BKQR/DefectGramSquare.lean) | `29249c8` | Pending non-Mathlib imports |
| `!=!` | [`RH_HilbertLimit.TwoRoutes.HausdorffMeasure`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/HausdorffMeasure.lean) | `29249c8` | Pending non-Mathlib imports |
| `!=!` | [`RH_HilbertLimit.TwoRoutes.MeasureResolvent`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/MeasureResolvent.lean) | `29249c8` | Pending non-Mathlib imports |
| `!=!` | [`RH_HilbertLimit.TwoRoutes.RouteTwoContractive`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/RouteTwoContractive.lean) | `29249c8` | Pending non-Mathlib imports |
| `!=!` | [`IsingCriticality.FinitePartition`](ISING_CRITICALITY/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/FinitePartition.lean) | `ba79cd9` | Static closure relative to Mathlib |
| `!=!` | [`IsingCriticality.Identification`](ISING_CRITICALITY/ba79cd935b51c0025c06fd683ff482b6a984bb25/IsingCriticality/Identification.lean) | `ba79cd9` | Static closure relative to Mathlib |
| `!=!` | [`QFB_ENDPOINT_CANDIDATE`](Mathbook/24ba524e194a0b19a12f4eb796642aa28a989343/QFB_ENDPOINT_CANDIDATE.lean) | `24ba524` | Static closure relative to Mathlib |
| `!=!` | [`AngularMaster.QQRHGeometry`](QUASIQUASI-RIEMANN-HYPOTHESIS/ae2d1401c94fa8d4c3c2d178d8a2965df0010718/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/AngularMaster/QQRHGeometry.lean) | `ae2d140` | Pending non-Mathlib imports |
| `!=!` | [`RiemannHypothesis.ComplexAnalysis.AntiHerglotz`](QUASIQUASI-RIEMANN-HYPOTHESIS/ae2d1401c94fa8d4c3c2d178d8a2965df0010718/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/RiemannHypothesis/ComplexAnalysis/AntiHerglotz.lean) | `ae2d140` | Static closure relative to Mathlib |

- randogelist/AHVRPNT: 3 extracted files, 0 statically import-closed, 5 distinct missing direct non-Mathlib imports.
- randogelist/Hilber-Vector-Resolvent-Theory: 4 extracted files, 0 statically import-closed, 7 distinct missing direct non-Mathlib imports.
- randogelist/ISING_CRITICALITY: 2 extracted files, 2 statically import-closed, 0 distinct missing direct non-Mathlib imports.
- randogelist/Mathbook: 1 extracted files, 1 statically import-closed, 0 distinct missing direct non-Mathlib imports.
- randogelist/QUASIQUASI-RIEMANN-HYPOTHESIS: 2 extracted files, 1 statically import-closed, 1 distinct missing direct non-Mathlib imports.

All 31 distinct direct Mathlib module paths were located at the pinned Mathlib revision. No Lean compilation or kernel audit was performed. No arithmetic-to-NSE bridge or optional criticality-link theorem is newly proved. The remaining indexed source queue consists solely of 23 Methboke identities; two unresolved source identity records remain separate.

## Full Methboke submodules — batch 28

**All 117/117 resolved indexed source identities are now available (`!=!`).** 94 were completed by copied sources and the remaining 23 by exact pinned submodules. The earlier 310 directly copied Lean files (259 statically import-closed relative to pinned Mathlib) remain unchanged. Two source identities remain unresolved and separately registered.

The full [Methboke submodule register](METHBOKE_SUBMODULES.json) preserves all eight observed branch heads, plus four historical indexed revisions. These are actual Git mode-160000 links, not copied stubs. The main snapshot contains 1,433 tracked Lean files. Counts across snapshots include duplicates; no theorem or import-closure claim follows.

| Role / observed branch | Full snapshot | Pin | Lean files |
| --- | --- | --- | ---: |
| main | [checkout](MethbokeFull) | [`fb78468`](https://github.com/randogelist/Methboke/tree/fb78468d9a9e3b6586b06b3461d485a4127a37e3) | 1433 |
| Historical indexed revision | [checkout](MethbokeHistorical/5a44e985c15a302110fd91d064431f1183e55857) | [`5a44e98`](https://github.com/randogelist/Methboke/tree/5a44e985c15a302110fd91d064431f1183e55857) | 1386 |
| Historical indexed revision | [checkout](MethbokeHistorical/b730e52ca1e4a661a83a09110378db542455097b) | [`b730e52`](https://github.com/randogelist/Methboke/tree/b730e52ca1e4a661a83a09110378db542455097b) | 504 |
| Historical indexed revision | [checkout](MethbokeHistorical/572fd9ee69a6b641f435cbfb2ef74e034809c583) | [`572fd9e`](https://github.com/randogelist/Methboke/tree/572fd9ee69a6b641f435cbfb2ef74e034809c583) | 709 |
| Historical indexed revision | [checkout](MethbokeHistorical/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef) | [`87ab6b4`](https://github.com/randogelist/Methboke/tree/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef) | 631 |
| codex/nse-a-r3-ehrenfest | [checkout](MethbokeBranches/codex/nse-a-r3-ehrenfest) | [`00165d8`](https://github.com/randogelist/Methboke/tree/00165d8d16770e2cb383a232249334200cd4bcca) | 1416 |
| codex/qfa | [checkout](MethbokeBranches/codex/qfa) | [`5f03b3f`](https://github.com/randogelist/Methboke/tree/5f03b3f02582e99d6225bff8d6476a9376f2645c) | 1398 |
| codex/rh-pnt-stopped-witness-b-tier | [checkout](MethbokeBranches/codex/rh-pnt-stopped-witness-b-tier) | [`e9d3b7d`](https://github.com/randogelist/Methboke/tree/e9d3b7dc9d5e466f39c419569de28ab8d9f7a8a2) | 1394 |
| integration/r3-datum-admission-main | [checkout](MethbokeBranches/integration/r3-datum-admission-main) | [`d8bb7f0`](https://github.com/randogelist/Methboke/tree/d8bb7f051174034a21e63e0d1d5de6db42c5ab95) | 1433 |
| integration/r3-initial-state-main | [checkout](MethbokeBranches/integration/r3-initial-state-main) | [`e5ba1a0`](https://github.com/randogelist/Methboke/tree/e5ba1a095a985a2b8e9c2caab03feceecdf98ed4) | 1436 |
| maintenance/cancel-obsolete-r3-initial-run | [checkout](MethbokeBranches/maintenance/cancel-obsolete-r3-initial-run) | [`5ed514f`](https://github.com/randogelist/Methboke/tree/5ed514fb04ae68cd0b69719facc4b197271944c9) | 1433 |
| maintenance/refresh-r3-datum-source-count | [checkout](MethbokeBranches/maintenance/refresh-r3-datum-source-count) | [`893a49b`](https://github.com/randogelist/Methboke/tree/893a49b6a301772334fe99909bd787db0c777856) | 1433 |

Initialize the primary and historical snapshot needed for the remaining indexed sources:

```sh
git submodule update --init -- LeanCutout/MethbokeFull LeanCutout/MethbokeHistorical/5a44e985c15a302110fd91d064431f1183e55857
```

Initialize all snapshots only when needed: `git submodule update --init --recursive`. Never use `--remote` to resolve these exact pinned source references. The full snapshots remain independent; existing copied sources and prior evidence are not migrated or deleted. Gitlink and source-path readback passed, but an actual clone/checkout, dependency compatibility, and Lean compilation were not tested.

## QQRH dependency-root closure — batch 29

**`!=!` — 5/5 project modules in the two indexed QQRH roots are now statically import-closed relative to pinned Mathlib.**

Added exact source at revision `ae2d1401c94fa8d4c3c2d178d8a2965df0010718`:

- [`AngularMaster.ZeroGeometry`](QUASIQUASI-RIEMANN-HYPOTHESIS/ae2d1401c94fa8d4c3c2d178d8a2965df0010718/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/AngularMaster/ZeroGeometry.lean)
- [`AWPIRH.ThetaEntire`](QUASIQUASI-RIEMANN-HYPOTHESIS/ae2d1401c94fa8d4c3c2d178d8a2965df0010718/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/AWPIRH/ThetaEntire.lean)
- [`AWPIRH.XiCore`](QUASIQUASI-RIEMANN-HYPOTHESIS/ae2d1401c94fa8d4c3c2d178d8a2965df0010718/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/QQRH_FULL_X_ANCHOR_2_LEAN_v0_1_0/AWPIRH/XiCore.lean)

All three full source texts matched the exact source-stage commit on readback. The eight direct Mathlib modules imported by XiCore were located at the retained Mathlib pin. The prior 310-file and 259-closed counts describe batch 28; the current totals are **313 copied files, 263 statically closed and 50 pending**. Resolved indexed source identities remain 117/117; two source-recovery records remain open. No new Lean verification, proof promotion, or build integration.

## AHVRPNT internal dependency-root assembly — batch 30

**`!=!` — 16/16 reachable internal AHVRPNT project modules are present. Full static import closure remains open.**

Exact source revision: `03d04eadf1a3f54943ee2020a54492f552deaab7`. Added 13 modules:

- [`AHVRPrimeContinuation`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeContinuation.lean) — external AHVR import dependency pending
- [`AHVRPrimeGrowth`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeGrowth.lean) — statically closed relative to pinned Mathlib
- [`AHVRPrimeReconstruction`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeReconstruction.lean) — external AHVR import dependency pending
- [`AHVRPrimeTaylor`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeTaylor.lean) — external AHVR import dependency pending
- [`AHVRPrimeTail`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeTail.lean) — statically closed relative to pinned Mathlib
- [`AHVRPrimeResponse`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeResponse.lean) — external AHVR import dependency pending
- [`AHVRPrimeRate`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeRate.lean) — statically closed relative to pinned Mathlib
- [`AHVRPrimeGerm`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeGerm.lean) — external AHVR import dependency pending
- [`AHVRPrimeMellin`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeMellin.lean) — external AHVR import dependency pending
- [`AHVRPrimeEuler`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeEuler.lean) — external AHVR import dependency pending
- [`AHVRPrimeIdentification`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeIdentification.lean) — external AHVR import dependency pending
- [`AHVRPrimeSpectral`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeSpectral.lean) — statically closed relative to pinned Mathlib
- [`AHVRPrimeZeros`](AHVRPNT/03d04eadf1a3f54943ee2020a54492f552deaab7/project/src/AHVRPrimeZeros.lean) — external AHVR import dependency pending

The three direct external imports `AHVRAssembly`, `AHVRBuild`, `AHVRCharacter` come from the separate path dependency `../../ahvr-4330-v1/project` declared by the pinned AHVRPNT `project/lakefile.toml` and `project/lake-manifest.json`. Its exact Git revision was not recovered. Upstream `manifest.json` lists base-file digests, not a Git pin; no hashing was performed. Four of the 16 modules are statically closed relative to the retained Mathlib pin. All 13 new files matched their full pinned source text on readback; all 14 distinct new direct Mathlib import paths were located. Current overall totals: **326 copied files, 267 statically closed, 59 pending**. Resolved indexed source identities remain 117/117; two source-recovery records remain open. No new Lean verification, proof promotion, or build integration.

## HVR BKQR dependency-root assembly — batch 31

**`!=!` — 12/12 project modules in the BKQR and RouteTwoContractive import closure present and statically closed relative to pinned Mathlib.**

Exact source revision: `29249c8ff158e97b20475320323206a29626e3b5`. Ten added modules:

- [`Derivations.BKQR.HardyCoefficientTransfer`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/Derivations/BKQR/HardyCoefficientTransfer.lean)
- [`Frontier.ContractiveOrbitFrontier`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/Frontier/ContractiveOrbitFrontier.lean)
- [`Frontier.FreeEnergyFrontier`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/Frontier/FreeEnergyFrontier.lean)
- [`Derivations.BKQR.ScalarProduct`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/Derivations/BKQR/ScalarProduct.lean)
- [`Frontier.OurFrontier`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/Frontier/OurFrontier.lean)
- [`Core.Observable`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/Core/Observable.lean)
- [`Frontier.BKQRHardyCoeffFrontier`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/Frontier/BKQRHardyCoeffFrontier.lean)
- [`Frontier.BKQRStrictPiFrontier`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/Frontier/BKQRStrictPiFrontier.lean)
- [`Frontier.BKQRPiFrontier`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/Frontier/BKQRPiFrontier.lean)
- [`Core.ActualThetaCayley`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/Core/ActualThetaCayley.lean)

The `DefectGramSquare` and `RouteTwoContractive` indexed roots are now statically closed. `HausdorffMeasure` and `MeasureResolvent` remain pending. Their five current direct missing modules are `RH_HilbertLimit.ActualMomentReality`, `RH_HilbertLimit.TwoRoutes.ActualPositivePrefix`, `RH_HilbertLimit.TwoRoutes.ActualResolventContinuation`, `RH_HilbertLimit.TwoRoutes.BernsteinMomentLimit`, `RH_HilbertLimit.TwoRoutes.ResolventAnalytic`. All 10 new files matched their full pinned source text on readback. Overall totals: **336 copied files, 279 statically closed, 57 pending**; 117/117 resolved indexed source identities unchanged. No new Lean verification or build integration.

## HVR measure-resolvent dependency assembly — batch 32

**`!=!` — 30 additional pinned source files extracted and matched on readback.** Full closure of the two remaining indexed roots is not yet established.

Exact source revision: `29249c8ff158e97b20475320323206a29626e3b5`. Added modules:

- [`RH_HilbertLimit.ActualMomentReality`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/ActualMomentReality.lean) — transitive project imports pending
- [`RH_HilbertLimit.TwoRoutes.ActualPositivePrefix`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/ActualPositivePrefix.lean) — transitive project imports pending
- [`RH_HilbertLimit.TwoRoutes.ActualResolventContinuation`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/ActualResolventContinuation.lean) — transitive project imports pending
- [`RH_HilbertLimit.TwoRoutes.BernsteinMomentLimit`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/BernsteinMomentLimit.lean) — statically closed
- [`RH_HilbertLimit.TwoRoutes.ResolventAnalytic`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/ResolventAnalytic.lean) — statically closed
- [`RH_HilbertLimit.ActualXi`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/ActualXi.lean) — statically closed
- [`AngularMaster.ComplexScaleProduct`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/AngularMaster/ComplexScaleProduct.lean) — transitive project imports pending
- [`RH_HilbertLimit.TwoRoutes.RouteOne`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/RouteOne.lean) — transitive project imports pending
- [`RH_HilbertLimit.TwoRoutes.PositiveMomentBridge`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/PositiveMomentBridge.lean) — statically closed
- [`RH_HilbertLimit.TwoRoutes.ActualHerglotzClosure`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/TwoRoutes/ActualHerglotzClosure.lean) — transitive project imports pending
- [`AWPIRH.ThetaEntire`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/AWPIRH/ThetaEntire.lean) — statically closed
- [`RH_HilbertLimit.Geometry`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/Geometry.lean) — statically closed
- [`RH_HilbertLimit.Bernstein`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/Bernstein.lean) — statically closed
- [`AngularMaster.ActualHadamard`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/AngularMaster/ActualHadamard.lean) — transitive project imports pending
- [`RH_HilbertLimit.ZeroBudgetCandidate`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/ZeroBudgetCandidate.lean) — transitive project imports pending
- [`RiemannHypothesis.RealZeros.EntireFunctions`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RiemannHypothesis/RealZeros/EntireFunctions.lean) — statically closed
- [`AWPIRH.XiCore`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/AWPIRH/XiCore.lean) — statically closed
- [`AngularMaster.ZeroExclusion`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/AngularMaster/ZeroExclusion.lean) — statically closed
- [`RiemannHypothesis.Xi.CanonicalProductPairedGrowth`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RiemannHypothesis/Xi/CanonicalProductPairedGrowth.lean) — transitive project imports pending
- [`RH_HilbertLimit.ActualCancellationWitness`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/ActualCancellationWitness.lean) — transitive project imports pending
- [`RiemannHypothesis.ComplexAnalysis.AntiHerglotz`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RiemannHypothesis/ComplexAnalysis/AntiHerglotz.lean) — statically closed
- [`RiemannHypothesis.ComplexAnalysis.LogDerivative`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RiemannHypothesis/ComplexAnalysis/LogDerivative.lean) — statically closed
- [`RiemannHypothesis.ComplexAnalysis.PoleProbe`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RiemannHypothesis/ComplexAnalysis/PoleProbe.lean) — statically closed
- [`RiemannHypothesis.RealZeros.Engine`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RiemannHypothesis/RealZeros/Engine.lean) — statically closed
- [`RiemannHypothesis.HadamardProduct.PairedCanonicalProductGrowth`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RiemannHypothesis/HadamardProduct/PairedCanonicalProductGrowth.lean) — transitive project imports pending
- [`RiemannHypothesis.Xi.CompletedLFunctionInstance`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RiemannHypothesis/Xi/CompletedLFunctionInstance.lean) — transitive project imports pending
- [`RH_HilbertLimit.AnalyticClosure`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/AnalyticClosure.lean) — transitive project imports pending
- [`RH_HilbertLimit.Cancellation`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/Cancellation.lean) — statically closed
- [`RH_HilbertLimit.EventualGrowth`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RH_HilbertLimit/EventualGrowth.lean) — transitive project imports pending
- [`RiemannHypothesis.ComplexAnalysis.RealSymmetry`](Hilber-Vector-Resolvent-Theory/29249c8ff158e97b20475320323206a29626e3b5/RiemannHypothesis/ComplexAnalysis/RealSymmetry.lean) — statically closed

All five previous direct missing imports are now present. Current missing direct project modules: `RH_HilbertLimit.CanonicalPowerSums`, `RH_HilbertLimit.GrowthStep`, `RH_HilbertLimit.SpectralExtraction`, `RiemannHypothesis.HadamardProduct.CanonicalProductDyadicGrowth`, `RiemannHypothesis.HadamardProduct.CompletedLFunction`, `RiemannHypothesis.HadamardProduct.PairedGenusOne`, `RiemannHypothesis.Xi.UnconditionalLagariasEquivalence`. The 46 distinct new direct Mathlib module paths were located at the existing pin; `Lean.Elab.Tactic.NormCast` and `Lean.Elab.Tactic.Omega` were located at the retained Lean v4.33.0 toolchain. HVR now contains **44 copied modules, 28 statically import-closed**. Overall totals: **366 copied, 295 statically closed, 71 pending**. Two indexed HVR roots remain open. No new Lean verification, proof promotion, or build integration.

## HVR complete indexed-root dependency assembly — batch 33

**`!=!` — 113/113 reachable project modules and 4/4 indexed HVR roots statically import-closed relative to pinned Mathlib and Lean toolchain.**

Exact source revision: `29249c8ff158e97b20475320323206a29626e3b5`. All 69 newly extracted files passed full-text readback. The [HVR import plan](HVR_IMPORT_PLAN.json) records the dependency-first order, all root-reachable project imports, source-stage readback evidence, and pinned external import paths. All 51 new direct Mathlib module paths were located at the retained pin; earlier Mathlib and toolchain paths remain recorded. Six of the 119 upstream tracked Lean files are outside this indexed-root dependency graph, and are not claimed extracted.

Batch 33 totals: **435 copied files, 380 statically closed, 55 pending**; 117/117 resolved indexed source identities unchanged. No new Lean verification, proof promotion, or build integration.

## QFB exact-revision dependencies — batch 34

**Batch 34:** QFB direct-frontier extraction at `f70d495` (5 new files) and `96033dd` (19 new files): all 24 prior direct missing imports matched on pinned source readback (`!=!`). The sibling SingularClosure package is located at each exact revision and uses the retained Lean/Mathlib pins. New deeper direct frontiers: 11 and 29; no complete QFB import closure claimed. Current totals: 459 copied, 380 statically closed, 79 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 8 | 0 | 11 |
| `96033dd` | 26 | 0 | 29 |

Each revision has two isolated source roots: `Quasi-Fefferman-B` and `regularity-B-assembly/Singular-Axiomatic-closure`. The latter is the relative Lake dependency recorded by the pinned upstream package; its manifest and toolchain match the retained pins. No change to active Lake or Netcup build.

| Cutout | Native source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`QuasiFeffermanB.Endpoints.CaloricBudget @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/CaloricBudget.lean) | 34 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.Endpoints.LerayHopfExistence @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/LerayHopfExistence.lean) | 34 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.TailChain @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/TailChain.lean) | 34 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalInitialPhysicalFourier @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalInitialPhysicalFourier.lean) | 34 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalLerayHopf @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLerayHopf.lean) | 34 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.CaloricH1Regularity @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricH1Regularity.lean) | 34 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.Endpoints.CaloricBudget @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/CaloricBudget.lean) | 34 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.Endpoints.LerayHopfExistence @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/LerayHopfExistence.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyPeriodicRepresentative @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPeriodicRepresentative.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyWeakContinuity @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyWeakContinuity.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.LHRestart @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/LHRestart.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.MeanPreservation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/MeanPreservation.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.PhysicalH1Admission @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/PhysicalH1Admission.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.RegularReference @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/RegularReference.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.RootContract @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/RootContract.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Semantics @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Semantics.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.TailChain @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailChain.lean) | 34 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalFourierInterpolation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalFourierInterpolation.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalGradientEnergyBound @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalGradientEnergyBound.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalInitialPhysicalFourier @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalInitialPhysicalFourier.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLerayHopf @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLerayHopf.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPhysicalH1 @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPhysicalH1.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveFlow @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveFlow.lean) | 34 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InitialCutoffBounds @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/InitialCutoffBounds.lean) | 34 | Static closure relative to Mathlib |

## QFB exact-revision dependencies — batch 35

**Batch 35:** QFB second dependency frontier at `f70d495` (11 new files) and `96033dd` (29 new files): all 40 previous direct missing imports copied and matched on pinned source readback (`!=!`). New deeper direct frontiers: 32 and 53; 3 additional source files are statically import-closed relative to Mathlib. No complete QFB import closure claimed. Current totals: 499 copied, 383 statically closed, 116 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 19 | 1 | 32 |
| `96033dd` | 55 | 2 | 53 |

| Cutout | Native source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`QuasiFeffermanB.CaloricNumericalAdmission @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricNumericalAdmission.lean) | 35 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.Endpoints.InitialCoefficients @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/InitialCoefficients.lean) | 35 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.Endpoints.LimitEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/LimitEnergy.lean) | 35 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.Endpoints.PhysicalMomentum @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/PhysicalMomentum.lean) | 35 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyPhysicalContinuity @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalContinuity.lean) | 35 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyPhysicalTrace @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalTrace.lean) | 35 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.RootAssembly @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RootAssembly.lean) | 35 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalCubeL2 @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalCubeL2.lean) | 35 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalGalerkin @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalGalerkin.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalH1Algebra @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalH1Algebra.lean) | 35 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalUniqueness @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalUniqueness.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricFlowControl @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricFlowControl.lean) | 35 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.CaloricNumericalAdmission @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricNumericalAdmission.lean) | 35 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.Endpoints.InitialCoefficients @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/InitialCoefficients.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.LimitEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/LimitEnergy.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.PhysicalMomentum @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/PhysicalMomentum.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyGlobalPhysical @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyGlobalPhysical.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyPhysicalContinuity @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPhysicalContinuity.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.PhysicalFourierL2 @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/PhysicalFourierL2.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.RootAssembly @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/RootAssembly.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.TimeTranslate @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TimeTranslate.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalCubeL2 @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalCubeL2.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalGalerkin @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalGalerkin.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalH1Algebra @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalH1Algebra.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositivePhysical @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositivePhysical.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveTimeSmooth @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveTimeSmooth.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSerrinEstimate @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSerrinEstimate.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSerrinUniqueness @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSerrinUniqueness.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSpaces @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSpaces.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSpacesCutoff @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSpacesCutoff.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalUniqueness @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalUniqueness.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalWeakGradient @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalWeakGradient.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalYoung @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalYoung.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSobolevRhs @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierSobolevRhs.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinEnergy.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InitialFourier @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/InitialFourier.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicFourierInjective @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicFourierInjective.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicSobolev @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicSobolev.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalBilinear @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalBilinear.lean) | 35 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalNSEIdentity @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalNSEIdentity.lean) | 35 | Static closure relative to Mathlib |

## QFB exact-revision dependencies — batch 36

**Batch 36:** QFB third dependency frontier at `f70d495` (32 new files) and `96033dd` (53 new files): all 85 previous direct missing imports copied and matched on pinned source readback (`!=!`). New deeper direct frontiers: 54 and 60; 2 additional source files are statically import-closed relative to Mathlib. No complete QFB import closure claimed. Current totals: 584 copied, 385 statically closed, 199 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 51 | 1 | 54 |
| `96033dd` | 108 | 4 | 60 |

| Cutout | Native source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`QuasiFeffermanB.CaloricAdmission @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricAdmission.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.CaloricFourierEstimate @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricFourierEstimate.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricGalerkinMajorant @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricGalerkinMajorant.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.Endpoints.FiniteTimeTest @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/FiniteTimeTest.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.Endpoints.TestProjection @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/TestProjection.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.Endpoints.WeakH0Limit @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/WeakH0Limit.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyDatumApproximation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyDatumApproximation.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyGlobalLimit @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyGlobalLimit.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyLimitEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyLimitEnergy.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyPeriodicRepresentative @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyPeriodicRepresentative.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyTransportContinuity @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyTransportContinuity.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyWeakContinuity @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyWeakContinuity.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.ExactAdmission @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/ExactAdmission.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.FiniteCaloricSchur @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/FiniteCaloricSchur.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.GoodTime @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/GoodTime.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.MeanPreservation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/MeanPreservation.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.RegularReference @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/RegularReference.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.SafeCutoff @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/SafeCutoff.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.TailEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/TailEnergy.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.TailUniqueness @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/TailUniqueness.lean) | 36 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalRegularityContracts @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRegularityContracts.lean) | 36 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalRoughTransport @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRoughTransport.lean) | 36 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSmoothCancellation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSmoothCancellation.lean) | 36 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSobolevDual @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevDual.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalWeakGradient @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalWeakGradient.lean) | 36 | Pending deeper imports |
| `!=!` | [`SingularClosure.FiniteParseval @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FiniteParseval.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinExistence @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinExistence.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinInvariant @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinInvariant.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InitialFourier @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/InitialFourier.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicFourierRealization @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicFourierRealization.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicSobolev @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicSobolev.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevLimitInitial @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevLimitInitial.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricAdmission @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricAdmission.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricCompactness @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricCompactness.lean) | 36 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.CaloricFourierEstimate @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricFourierEstimate.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricGalerkinMajorant @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricGalerkinMajorant.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.FiniteTimeTest @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/FiniteTimeTest.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.TestProjection @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/TestProjection.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Endpoints.WeakH0Limit @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/Endpoints/WeakH0Limit.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyDatumApproximation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyDatumApproximation.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyGlobalLimit @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyGlobalLimit.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyH1Realization @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyH1Realization.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyLimitEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyLimitEnergy.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyTransportContinuity @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyTransportContinuity.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.FiniteCaloricSchur @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/FiniteCaloricSchur.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.GoodTime @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/GoodTime.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.SafeCutoff @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/SafeCutoff.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.SpatialAdmission @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/SpatialAdmission.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.TailEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailEnergy.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.TailUniqueness @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/TailUniqueness.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalAdmissibleTimes @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalAdmissibleTimes.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLocalUniqueness @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLocalUniqueness.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPeriodicIBP @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPeriodicIBP.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositivePressure @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositivePressure.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRegularityContracts @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRegularityContracts.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRelativeEnergyIntegrable @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRelativeEnergyIntegrable.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRelativeEnergyTransport @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRelativeEnergyTransport.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRoughHolder @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRoughHolder.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRoughTransport @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRoughTransport.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSerrinTime @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSerrinTime.lean) | 36 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSmoothCancellation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSmoothCancellation.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSmoothEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSmoothEnergy.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSmoothLpContinuity @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSmoothLpContinuity.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevDual @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevDual.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalWeakMomentum @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalWeakMomentum.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.EnstrophyInequality @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/EnstrophyInequality.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FiniteHessian @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FiniteHessian.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FiniteParseval @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FiniteParseval.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierIntegral @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierIntegral.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSobolevProduct @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierSobolevProduct.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinAlgebra @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinAlgebra.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinExistence @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinExistence.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinInvariant @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinInvariant.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InfiniteFourierPressure @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/InfiniteFourierPressure.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicCover @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicCover.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicFourierRealization @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicFourierRealization.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicPoincare @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicPoincare.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalProjection @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalProjection.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalTimeDerivative @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalTimeDerivative.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothFourierLaplacian @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothFourierLaplacian.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevLimitInitial @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevLimitInitial.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevScaleTimeSmooth @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevScaleTimeSmooth.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevTrajectoryCalculus @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevTrajectoryCalculus.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongCoefficientContracts @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/StrongCoefficientContracts.lean) | 36 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.TorusGalerkinSobolev @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/TorusGalerkinSobolev.lean) | 36 | Static closure relative to Mathlib |

## QFB exact-revision dependencies — batch 37

**Batch 37:** QFB fourth dependency frontier at `f70d495` (54 new files) and `96033dd` (60 new files): all 114 previous direct missing imports copied and matched on pinned source readback (`!=!`). New deeper direct frontiers: 54 and 36; 8 additional source files are statically import-closed relative to Mathlib. No complete QFB import closure claimed. Current totals: 698 copied, 393 statically closed, 305 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 105 | 5 | 54 |
| `96033dd` | 168 | 8 | 36 |

| Cutout | Native source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`QuasiFeffermanB.CaloricBootstrap @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricBootstrap.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricConstants @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricConstants.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricFrequencyGeometry @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricFrequencyGeometry.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricGalerkinBudget @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricGalerkinBudget.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricH1Regularity @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricH1Regularity.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.CaloricKernel @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricKernel.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricMultiplier @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricMultiplier.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricPhysicalControl @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricPhysicalControl.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.CriticalTimeBudget @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CriticalTimeBudget.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyFiniteWeakPairing @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyFiniteWeakPairing.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyGalerkinCompactness @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyGalerkinCompactness.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyGlobalCoefficient @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyGlobalCoefficient.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyGlobalPhysical @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyGlobalPhysical.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyLimitCompatibility @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyLimitCompatibility.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyTestDecay @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyTestDecay.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.FourierEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/FourierEnergy.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.LHRestart @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/LHRestart.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.PhysicalFourierL2 @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/PhysicalFourierL2.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.PhysicalH1Admission @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/PhysicalH1Admission.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.SpatialAdmission @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/SpatialAdmission.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.TailRegularity @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/TailRegularity.lean) | 37 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.ThetaResolvent @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/ThetaResolvent.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.ThetaSchur @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/ThetaSchur.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.ZeroData @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/ZeroData.lean) | 37 | Pending deeper imports |
| `!=!` | [`SingularClosure.CoordinateAverageOrthogonal @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CoordinateAverageOrthogonal.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalClassicalWeakMomentum @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalClassicalWeakMomentum.lean) | 37 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalInitialEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalInitialEnergy.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitFatou @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitFatou.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitUniform @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitUniform.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPeriodicIBP @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPeriodicIBP.lean) | 37 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPhysicalH1 @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPhysicalH1.lean) | 37 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPositiveFlow @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveFlow.lean) | 37 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSerrinUniqueness @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSerrinUniqueness.lean) | 37 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSobolevAnalytic @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevAnalytic.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSpacesCutoff @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSpacesCutoff.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSpacesEmbedding @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSpacesEmbedding.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalUniformBounds @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalUniformBounds.lean) | 37 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalWeakMomentum @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalWeakMomentum.lean) | 37 | Pending deeper imports |
| `!=!` | [`SingularClosure.DissipativeODE @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/DissipativeODE.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierIntegral @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierIntegral.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinAlgebra @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinAlgebra.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinEnergy.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinReality @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinReality.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HilbertChannels @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HilbertChannels.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LerayPressure @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/LerayPressure.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicCover @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicCover.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicFourierInjective @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicFourierInjective.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicPoincare @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicPoincare.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalParseval @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalParseval.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalProjection @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalProjection.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothFourierLaplacian @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothFourierLaplacian.lean) | 37 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevFourierConstraints @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevFourierConstraints.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevL2Realization @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevL2Realization.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevSmoothRealization @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevSmoothRealization.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricBootstrap @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricBootstrap.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricConstants @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricConstants.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricFrequencyGeometry @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricFrequencyGeometry.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricGalerkinBudget @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricGalerkinBudget.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricH2 @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricH2.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricKernel @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricKernel.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricMultiplier @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricMultiplier.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricPhysicalControl @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricPhysicalControl.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CriticalTimeBudget @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CriticalTimeBudget.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyFiniteWeakPairing @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyFiniteWeakPairing.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyGalerkinCompactness @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyGalerkinCompactness.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyGlobalCoefficient @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyGlobalCoefficient.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyLimitCompatibility @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyLimitCompatibility.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.EnergyTestDecay @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyTestDecay.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.ThetaResolvent @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ThetaResolvent.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.ThetaSchur @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ThetaSchur.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.ZeroData @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ZeroData.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CanonicalRhsSobolev @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CanonicalRhsSobolev.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CoordinateAverageOrthogonal @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CoordinateAverageOrthogonal.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalClassicalWeakMomentum @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalClassicalWeakMomentum.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalInitialEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalInitialEnergy.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitFatou @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitFatou.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitUniform @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitUniform.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPhysicalLpZero @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPhysicalLpZero.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPhysicalQuantitative @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPhysicalQuantitative.lean) | 37 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPositiveSpacetime @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveSpacetime.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRelativeEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRelativeEnergy.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRelativeNonlinear @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRelativeNonlinear.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSmoothEnergyNorm @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSmoothEnergyNorm.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSmoothParseval @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSmoothParseval.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevAnalytic @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevAnalytic.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSpacesEmbedding @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSpacesEmbedding.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSpatialNormMeasurable @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSpatialNormMeasurable.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceClosure @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceClosure.lean) | 37 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalUniformBounds @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalUniformBounds.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.DissipativeODE @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/DissipativeODE.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.EnstrophyAbsorption @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/EnstrophyAbsorption.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierProduct @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierProduct.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSobolevOperators @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierSobolevOperators.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierTransport @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierTransport.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Galerkin @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/Galerkin.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinReality @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinReality.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinTimeDerivative @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinTimeDerivative.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderEstimate @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderEstimate.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HilbertChannels @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HilbertChannels.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InfiniteScalarProduct @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/InfiniteScalarProduct.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LerayPressure @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/LerayPressure.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicNonlinear @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicNonlinear.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalChannels @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalChannels.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalEnergy.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalEnstrophy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalEnstrophy.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalParseval @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalParseval.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothDatumSobolev @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothDatumSobolev.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothEvaluation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothEvaluation.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothSixEnstrophy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothSixEnstrophy.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevFourierConstraints @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevFourierConstraints.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevL2Realization @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevL2Realization.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevPressure @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevPressure.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevSmoothRealization @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevSmoothRealization.lean) | 37 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.TorusSobolev @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/TorusSobolev.lean) | 37 | Static closure relative to Mathlib |

## QFB exact-revision dependencies — batch 38

**Batch 38:** QFB fifth dependency frontier at `f70d495` (54 new files) and `96033dd` (36 new files): all 90 previous direct missing imports copied and matched on pinned source readback (`!=!`). New deeper direct frontiers: 39 and 21; 81 additional source files are statically import-closed relative to Mathlib, including 58 previously extracted files. No complete QFB import closure claimed. Current totals: 788 copied, 474 statically closed, 314 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 159 | 13 | 39 |
| `96033dd` | 204 | 81 | 21 |

| Cutout | Native source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`QuasiFeffermanB.CaloricBarrier @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricBarrier.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricConvolution @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricConvolution.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricEnstrophy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricEnstrophy.lean) | 38 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.CaloricFiniteNorm @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricFiniteNorm.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricFlowControl @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricFlowControl.lean) | 38 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.CaloricFourierBridge @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricFourierBridge.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.Cutoff @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/Cutoff.lean) | 38 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyH1Realization @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyH1Realization.lean) | 38 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.LHEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/LHEnergy.lean) | 38 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.LHExistence @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/LHExistence.lean) | 38 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.ThetaLattice @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/ThetaLattice.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.TimeTranslate @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/TimeTranslate.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.CoordinateAverage @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CoordinateAverage.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CountableCompactExtraction @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CountableCompactExtraction.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalAdmissibleTimes @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalAdmissibleTimes.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalEnergy.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalFourierInterpolation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalFourierInterpolation.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalGradientEnergyBound @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalGradientEnergyBound.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalLimit @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimit.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitGlobal @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitGlobal.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitTail @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitTail.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLocalUniqueness @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLocalUniqueness.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPhysicalLpZero @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPhysicalLpZero.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositivePhysical @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositivePhysical.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPositiveTimeSmooth @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveTimeSmooth.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRelativeEnergyIntegrable @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRelativeEnergyIntegrable.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalRelativeEnergyTransport @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRelativeEnergyTransport.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSmoothEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSmoothEnergy.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSmoothLpContinuity @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSmoothLpContinuity.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSpaces @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSpaces.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTimeDerivative @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTimeDerivative.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.EnstrophyAbsorption @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/EnstrophyAbsorption.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.EnstrophyInequality @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/EnstrophyInequality.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FiniteHessian @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FiniteHessian.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierLimitEquation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierLimitEquation.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSeriesCalculus @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierSeriesCalculus.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSobolevOperators @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierSobolevOperators.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSobolevRhs @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierSobolevRhs.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Galerkin @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/Galerkin.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinTimeDerivative @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinTimeDerivative.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderEstimate @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderEstimate.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InitialCutoffBounds @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/InitialCutoffBounds.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LatticeSobolevSummability @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/LatticeSobolevSummability.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalBilinear @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalBilinear.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalChannels @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalChannels.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalEnergy.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalEnstrophy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalEnstrophy.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalNSEIdentity @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalNSEIdentity.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.SixChannels @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SixChannels.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothDatumSobolev @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothDatumSobolev.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothSixEnstrophy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothSixEnstrophy.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevArzelaAscoli @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevArzelaAscoli.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongAccumulation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/StrongAccumulation.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.TorusSobolev @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/TorusSobolev.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricBarrier @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricBarrier.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricConvolution @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricConvolution.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricEnstrophy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricEnstrophy.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricFiniteNorm @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricFiniteNorm.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricFourierBridge @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricFourierBridge.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricSmoothing @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/CaloricSmoothing.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.LHEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/LHEnergy.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.LHExistence @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/LHExistence.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.ThetaLattice @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ThetaLattice.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Admission @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/Admission.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Contracts @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/Contracts.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CoordinateAverage @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CoordinateAverage.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CountableCompactExtraction @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CountableCompactExtraction.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalEnergy.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimit @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimit.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitGlobal @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitGlobal.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitRepresentatives @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitRepresentatives.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalLimitTail @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitTail.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalQuantitative @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalQuantitative.lean) | 38 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalTimeDerivative @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTimeDerivative.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierDecay @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierDecay.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierLimitEquation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierLimitEquation.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSeriesCalculus @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierSeriesCalculus.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinEnergyIntegral @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinEnergyIntegral.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderGalerkin @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderGalerkin.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderProduct @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderProduct.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderTimeModulus @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderTimeModulus.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LatticeSobolevSummability @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/LatticeSobolevSummability.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LerayL2Contraction @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/LerayL2Contraction.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SixChannels @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SixChannels.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothSixOrthogonal @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothSixOrthogonal.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevArzelaAscoli @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevArzelaAscoli.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevCoefficientCalculus @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevCoefficientCalculus.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevLimitBounds @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevLimitBounds.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevSpacetimeSmooth @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevSpacetimeSmooth.lean) | 38 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongAccumulation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/StrongAccumulation.lean) | 38 | Static closure relative to Mathlib |

## QFB exact-revision dependencies — batch 39

**Batch 39:** QFB sixth dependency frontier at `f70d495` (39 new files) and `96033dd` (21 new files): all 60 previous direct missing imports copied and matched on pinned source readback (`!=!`). New deeper direct frontiers: 24 and 16; 99 additional source files are statically import-closed relative to Mathlib, including 76 previously extracted files. No complete QFB import closure claimed. Current totals: 848 copied, 573 statically closed, 275 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 198 | 88 | 24 |
| `96033dd` | 225 | 105 | 16 |

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`QuasiFeffermanB.EnergyTimeCompactness @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/EnergyTimeCompactness.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.ThetaGaussian @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/Quasi-Fefferman-B/QuasiFeffermanB/ThetaGaussian.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Ax6ExactBudget @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/Ax6ExactBudget.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CanonicalGalerkin @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CanonicalGalerkin.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalGalerkinTrajectory @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalGalerkinTrajectory.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitTimeL2 @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitTimeL2.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalNegativeTransport @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalNegativeTransport.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveLimit @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveLimit.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveTimeHighOrder @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveTimeHighOrder.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveTimeSeed @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveTimeSeed.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTrace @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTrace.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceGalerkin @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceGalerkin.lean) | 39 | Pending deeper imports |
| `!=!` | [`SingularClosure.CubicBudget @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CubicBudget.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierPressure @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierPressure.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinCoefficientCompactness @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinCoefficientCompactness.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderAccumulation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderAccumulation.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderRhs @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderRhs.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmallDataAX6Closure @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmallDataAX6Closure.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothSixProjectionAlgebra @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothSixProjectionAlgebra.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevTimeModulus @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevTimeModulus.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongSobolevRealization @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/StrongSobolevRealization.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricCompactness @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricCompactness.lean) | 39 | Pending deeper imports |
| `!=!` | [`QuasiFeffermanB.EnergyTimeCompactness @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/EnergyTimeCompactness.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.ThetaGaussian @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/ThetaGaussian.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Admission @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/Admission.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Ax6ExactBudget @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/Ax6ExactBudget.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CanonicalGalerkin @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CanonicalGalerkin.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Contracts @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/Contracts.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalGalerkinTrajectory @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalGalerkinTrajectory.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitTimeL2 @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitTimeL2.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalNegativeTransport @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalNegativeTransport.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositivePressure @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositivePressure.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveTimeSeed @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveTimeSeed.lean) | 39 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalRelativeEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRelativeEnergy.lean) | 39 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalRelativeNonlinear @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRelativeNonlinear.lean) | 39 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSerrinEstimate @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSerrinEstimate.lean) | 39 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSerrinTime @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSerrinTime.lean) | 39 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSmoothParseval @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSmoothParseval.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTrace @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTrace.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalYoung @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalYoung.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CubicBudget @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CubicBudget.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierDecay @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierDecay.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierPressure @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierPressure.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierSobolevProduct @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierSobolevProduct.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinCoefficientCompactness @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinCoefficientCompactness.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinEnergyIntegral @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinEnergyIntegral.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderGalerkin @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderGalerkin.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderProduct @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderProduct.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InfiniteFourierPressure @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/InfiniteFourierPressure.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LerayL2Contraction @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/LerayL2Contraction.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PeriodicNonlinear @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PeriodicNonlinear.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.PhysicalTimeDerivative @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/PhysicalTimeDerivative.lean) | 39 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmallDataAX6Closure @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmallDataAX6Closure.lean) | 39 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmoothSixOrthogonal @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothSixOrthogonal.lean) | 39 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevScaleTimeSmooth @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevScaleTimeSmooth.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevTimeModulus @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevTimeModulus.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevTrajectoryCalculus @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevTrajectoryCalculus.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongCoefficientContracts @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/StrongCoefficientContracts.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongSobolevRealization @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/StrongSobolevRealization.lean) | 39 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.TorusGalerkinSobolev @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/TorusGalerkinSobolev.lean) | 39 | Static closure relative to Mathlib |

## QFB exact-revision dependencies — batch 40

**Batch 40:** QFB seventh dependency frontier at `f70d495` (24 new files) and `96033dd` (16 new files): all 40 previous direct missing imports copied and matched on pinned source readback (`!=!`). New deeper direct frontiers: 17 and 11; 21 additional source files are statically import-closed relative to Mathlib, including 7 previously extracted files. No complete QFB import closure claimed. Current totals: 888 copied, 594 statically closed, 294 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 222 | 102 | 17 |
| `96033dd` | 241 | 112 | 11 |

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`SingularClosure.CriticalHolder @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalHolder.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitEquation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitEquation.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalNegativeEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalNegativeEnergy.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalNonlinear @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalNonlinear.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveLimitCalculus @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveLimitCalculus.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveTimeEnergy @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveTimeEnergy.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveTimeScalar @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveTimeScalar.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolev @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolev.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTracePrimitive @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTracePrimitive.lean) | 40 | Pending deeper imports |
| `!=!` | [`SingularClosure.GalerkinGlobal @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinGlobal.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LinearBudget @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/LinearBudget.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmallDataAX6 @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmallDataAX6.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothSixChannels @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothSixChannels.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevTimeL2Compactness @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevTimeL2Compactness.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongTimeBounds @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/StrongTimeBounds.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.UniformStrongBounds @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/UniformStrongBounds.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricH2 @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricH2.lean) | 40 | Pending deeper imports |
| `!=!` | [`SingularClosure.CanonicalRhsSobolev @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CanonicalRhsSobolev.lean) | 40 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalHolder @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalHolder.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalNegativeEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalNegativeEnergy.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalNonlinear @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalNonlinear.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPhysicalQuantitative @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPhysicalQuantitative.lean) | 40 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPositiveSpacetime @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveSpacetime.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveTimeScalar @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveTimeScalar.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalRoughHolder @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalRoughHolder.lean) | 40 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSmoothEnergyNorm @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSmoothEnergyNorm.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolev @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolev.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSpatialNormMeasurable @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSpatialNormMeasurable.lean) | 40 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalTraceClosure @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceClosure.lean) | 40 | Pending deeper imports |
| `!=!` | [`SingularClosure.FourierProduct @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierProduct.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.FourierTransport @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/FourierTransport.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.GalerkinGlobal @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/GalerkinGlobal.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.InfiniteScalarProduct @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/InfiniteScalarProduct.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmallDataAX6 @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmallDataAX6.lean) | 40 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmoothEvaluation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothEvaluation.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SmoothSixProjectionAlgebra @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothSixProjectionAlgebra.lean) | 40 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevPressure @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevPressure.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevTimeL2Compactness @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevTimeL2Compactness.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.StrongTimeBounds @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/StrongTimeBounds.lean) | 40 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.UniformStrongBounds @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/UniformStrongBounds.lean) | 40 | Static closure relative to Mathlib |

## QFB exact-revision dependencies — batch 41

**Batch 41:** QFB eighth dependency frontier at `f70d495` (17 new files) and `96033dd` (11 new files): all 28 previous direct missing imports copied and matched on pinned source readback (`!=!`). New deeper direct frontiers: 7 and 2; 161 additional source files are statically import-closed relative to Mathlib, including 141 previously extracted files. No complete QFB import closure claimed. Current totals: 916 copied, 755 statically closed, 161 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 239 | 139 | 7 |
| `96033dd` | 252 | 236 | 2 |

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`SingularClosure.ConvectionBound @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/ConvectionBound.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CoordinateAverageCalculus @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CoordinateAverageCalculus.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalComplexSobolev @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalComplexSobolev.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalDissipation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalDissipation.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalInvariant @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalInvariant.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevInterpolation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevInterpolation.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevMass @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevMass.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevSpectral @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevSpectral.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevVector @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevVector.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceStrong @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceStrong.lean) | 41 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevInterpolation @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevInterpolation.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`QuasiFeffermanB.CaloricSmoothing @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/Quasi-Fefferman-B/QuasiFeffermanB/CaloricSmoothing.lean) | 41 | Pending deeper imports |
| `!=!` | [`SingularClosure.ConvectionBound @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/ConvectionBound.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalComplexSobolev @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalComplexSobolev.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalDissipation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalDissipation.lean) | 41 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalInvariant @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalInvariant.lean) | 41 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalLimitRepresentatives @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitRepresentatives.lean) | 41 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalQuantitative @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalQuantitative.lean) | 41 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSobolevInterpolation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevInterpolation.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevMass @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevMass.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevSpectral @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevSpectral.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalSobolevVector @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalSobolevVector.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderTimeModulus @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderTimeModulus.lean) | 41 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmoothSixChannels @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SmoothSixChannels.lean) | 41 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevCoefficientCalculus @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevCoefficientCalculus.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevInterpolation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevInterpolation.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevLimitBounds @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevLimitBounds.lean) | 41 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.SobolevSpacetimeSmooth @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/SobolevSpacetimeSmooth.lean) | 41 | Static closure relative to Mathlib |

## QFB exact-revision dependencies — batch 42

**Batch 42:** QFB ninth dependency frontier at `f70d495` (7 new files) and `96033dd` (2 new files): all 9 previous direct missing imports copied and matched on pinned source readback (`!=!`). New deeper direct frontiers: 4 and 2; 90 additional source files are statically import-closed relative to Mathlib, including 85 previously extracted files. No complete QFB import closure claimed. Current totals: 925 copied, 845 statically closed, 80 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 246 | 228 | 4 |
| `96033dd` | 254 | 237 | 2 |

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`SingularClosure.CriticalTraceAnnulus @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceAnnulus.lean) | 42 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalTraceLimit @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceLimit.lean) | 42 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CoordinateAverageCalculus @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CoordinateAverageCalculus.lean) | 42 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveLimit @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveLimit.lean) | 42 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPositiveTimeHighOrder @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveTimeHighOrder.lean) | 42 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalTraceGalerkin @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceGalerkin.lean) | 42 | Pending deeper imports |
| `!=!` | [`SingularClosure.HighOrderAccumulation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderAccumulation.lean) | 42 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.HighOrderRhs @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/HighOrderRhs.lean) | 42 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.LinearBudget @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/LinearBudget.lean) | 42 | Static closure relative to Mathlib |

## QFB exact-revision dependencies — batch 43

**Batch 43:** QFB tenth dependency frontier at `f70d495` (4 new files) and `96033dd` (2 new files): all 6 previous direct missing imports copied and matched on pinned source readback (`!=!`). New deeper direct frontiers: 1 and 1; 8 additional source files are statically import-closed relative to Mathlib, including 4 previously extracted files. No complete QFB import closure claimed. Current totals: 931 copied, 853 statically closed, 78 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 250 | 235 | 1 |
| `96033dd` | 256 | 238 | 1 |

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`SingularClosure.CriticalTraceFourier @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceFourier.lean) | 43 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalTraceTail @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceTail.lean) | 43 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalLimitEquation @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalLimitEquation.lean) | 43 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveLimitCalculus @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveLimitCalculus.lean) | 43 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalPositiveTimeEnergy @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalPositiveTimeEnergy.lean) | 43 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTracePrimitive @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTracePrimitive.lean) | 43 | Pending deeper imports |

## QFB exact-revision dependencies — batch 44

**Batch 44:** QFB eleventh dependency frontier at `f70d495` (1 new file) and `96033dd` (1 new file): both previous direct missing imports copied and matched on pinned source readback (`!=!`). `96033dd` has complete 257/257 static import closure relative to pinned Mathlib and toolchain (`!=!`). New deeper direct frontiers: 2 and 0; 19 additional source files are statically import-closed relative to Mathlib, including 18 previously extracted files. Current totals: 933 copied, 872 statically closed, 61 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 251 | 235 | 2 |
| `96033dd` | 257 | 257 | 0 |

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`SingularClosure.CriticalTraceBand @ 96033dd`](Methlib/96033dd69c994bec337a87369a6c27256e724980/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceBand.lean) | 44 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceStrong @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceStrong.lean) | 44 | Pending deeper imports |

## QFB exact-revision dependencies — batch 45

**Batch 45:** QFB final trace dependency chain at `f70d495`: all 5 files (two prior direct imports and three deeper imports) copied and matched on pinned source readback (`!=!`). Both exact-revision QFB slices now have complete static import closure relative to pinned Mathlib and toolchain: `f70d495` 256/256 and `96033dd` 257/257 (`!=!`). 21 additional files are statically import-closed, including 16 previously extracted files. Current totals: 938 copied, 893 statically closed, 45 pending. No new Lean verification.

| Exact Methlib revision | Extracted modules | Statically closed | Deeper direct missing imports |
| --- | ---: | ---: | ---: |
| `f70d495` | 256 | 256 | 0 |
| `96033dd` | 257 | 257 | 0 |

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`SingularClosure.CriticalTraceAnnulus @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceAnnulus.lean) | 45 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceLimit @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceLimit.lean) | 45 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceFourier @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceFourier.lean) | 45 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceTail @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceTail.lean) | 45 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalTraceBand @ f70d495`](Methlib/f70d495e952c952ccc87a390194dd1621643a233/regularity-B-assembly/Singular-Axiomatic-closure/SingularClosure/CriticalTraceBand.lean) | 45 | Static closure relative to Mathlib |

Earlier batch tables record status at the time of extraction; the current QFB status is the complete closure above and in the manifest.

## SingularClosure exact-revision dependencies — batch 46

**Batch 46:** SingularClosure first dependency frontier at `572fd9e`: all 38 previous direct SingularClosure imports copied and matched on exact pinned source readback (`!=!`). The copied SingularClosure slice now contains 61 modules; the revision also has one copied FDSNR3 module. 51 deeper SingularClosure direct imports and 6 separate FDSNR3 direct imports remain. 1 additional source file is statically import-closed relative to Mathlib. Current totals: 976 copied, 894 statically closed, 82 pending. Full pinned Methboke submodule retained. No new Lean verification.

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`SingularClosure.CriticalComplexSobolev @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalComplexSobolev.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalEnergy @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalEnergy.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalGalerkinTrajectory @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalGalerkinTrajectory.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalGlobalLp @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalGlobalLp.lean) | 46 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.CriticalGlobalSerrin @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalGlobalSerrin.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalHolder @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalHolder.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalInitialPhysicalFourier @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalInitialPhysicalFourier.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalLimitGlobal @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalLimitGlobal.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalLimitRepresentatives @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalLimitRepresentatives.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPositiveLimit @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveLimit.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPositivePhysical @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositivePhysical.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPositiveTimeSmooth @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveTimeSmooth.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSobolevInterpolation @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSobolevInterpolation.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSobolevMass @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSobolevMass.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSobolevSpectral @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSobolevSpectral.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSobolevVector @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSobolevVector.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalStrongLerayHopf @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalStrongLerayHopf.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalTraceStrong @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTraceStrong.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalWeakMomentum @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalWeakMomentum.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.FourierProduct @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FourierProduct.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.FourierSobolevRhs @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FourierSobolevRhs.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.GalerkinEnergy @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/GalerkinEnergy.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.InitialCutoffBounds @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/InitialCutoffBounds.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.LerayL2Contraction @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/LerayL2Contraction.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.PeriodicFourierInjective @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/PeriodicFourierInjective.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.PeriodicPoincare @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/PeriodicPoincare.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.PhysicalEnergy @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/PhysicalEnergy.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.PhysicalNSEIdentity @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/PhysicalNSEIdentity.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.PhysicalProjection @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/PhysicalProjection.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmallDataAX6Closure @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmallDataAX6Closure.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmallDataQuantitative @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmallDataQuantitative.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmallDataUniqueness @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmallDataUniqueness.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmoothFourierLaplacian @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmoothFourierLaplacian.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevArzelaAscoli @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SobolevArzelaAscoli.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevL2Realization @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SobolevL2Realization.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevSmoothRealization @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SobolevSmoothRealization.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevSpacetimeSmooth @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SobolevSpacetimeSmooth.lean) | 46 | Pending deeper imports |
| `!=!` | [`SingularClosure.TorusGalerkinSobolev @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/TorusGalerkinSobolev.lean) | 46 | Pending deeper imports |

## SingularClosure and FDSNR3 exact-revision dependencies — batch 47

**Batch 47:** Exact-revision dependency frontier at `572fd9e`: all 57 previous direct imports copied and matched on exact pinned source readback (`!=!`), including 51 SingularClosure and 6 FDSNR3 files. The copied slice contains 112 SingularClosure and 7 FDSNR3 modules. 48 deeper SingularClosure and 9 forced-family direct imports remain. Current totals: 1033 copied, 894 statically closed, 139 pending. Full pinned Methboke submodule retained. No new Lean verification.

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`MethbokeAddon.FDSNR3.CorrectionAdmission @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/CorrectionAdmission.lean) | 47 | Pending deeper imports |
| `!=!` | [`MethbokeAddon.FDSNR3.CrossingTimePhase @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/CrossingTimePhase.lean) | 47 | Pending deeper imports |
| `!=!` | [`MethbokeAddon.FDSNR3.FrequencyCutoff @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/FrequencyCutoff.lean) | 47 | Pending deeper imports |
| `!=!` | [`MethbokeAddon.FDSNR3.LocalizedSeed @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/LocalizedSeed.lean) | 47 | Pending deeper imports |
| `!=!` | [`MethbokeAddon.FDSNR3.PhysicalFamily @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/PhysicalFamily.lean) | 47 | Pending deeper imports |
| `!=!` | [`MethbokeAddon.FDSNR3.TranslationRigidity @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/TranslationRigidity.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CanonicalGalerkin @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CanonicalGalerkin.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalClassicalWeakMomentum @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalClassicalWeakMomentum.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalCubeL2 @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalCubeL2.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalGalerkin @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalGalerkin.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalHomogeneousL6 @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalHomogeneousL6.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalLimit @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalLimit.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalLimitFatou @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalLimitFatou.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalLimitTimeL2 @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalLimitTimeL2.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPhysicalQuantitative @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPhysicalQuantitative.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPositiveLimitCalculus @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveLimitCalculus.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPositivePressure @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositivePressure.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalPositiveTimeHighOrder @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveTimeHighOrder.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSerrinUniqueness @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSerrinUniqueness.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSobolevAnalytic @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSobolevAnalytic.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalSobolevDual @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSobolevDual.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalStrongLerayHopfGradient @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalStrongLerayHopfGradient.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalTraceAnnulus @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTraceAnnulus.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalTraceGalerkin @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTraceGalerkin.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.CriticalTraceLimit @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalTraceLimit.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.EnstrophyAbsorption @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/EnstrophyAbsorption.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.EnstrophyInequality @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/EnstrophyInequality.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.FiniteHessian @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FiniteHessian.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.FiniteParseval @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FiniteParseval.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.FourierDecay @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FourierDecay.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.FourierSeriesCalculus @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FourierSeriesCalculus.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.FourierSobolevProduct @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/FourierSobolevProduct.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.GalerkinAlgebra @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/GalerkinAlgebra.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.GalerkinEnergyIntegral @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/GalerkinEnergyIntegral.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.GalerkinExistence @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/GalerkinExistence.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.GalerkinReality @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/GalerkinReality.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.HilbertChannels @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/HilbertChannels.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.InitialFourier @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/InitialFourier.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.LatticeSobolevSummability @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/LatticeSobolevSummability.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.LerayPressure @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/LerayPressure.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.PeriodicFourierRealization @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/PeriodicFourierRealization.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.PeriodicNonlinear @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/PeriodicNonlinear.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.PeriodicSobolev @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/PeriodicSobolev.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.PhysicalBilinear @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/PhysicalBilinear.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.PhysicalChannels @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/PhysicalChannels.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.PhysicalTimeDerivative @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/PhysicalTimeDerivative.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmallDataAX6 @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmallDataAX6.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmallDataSerrin @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmallDataSerrin.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmoothDatumSobolev @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmoothDatumSobolev.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmoothEvaluation @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmoothEvaluation.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.SmoothSixEnstrophy @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmoothSixEnstrophy.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevScaleTimeSmooth @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SobolevScaleTimeSmooth.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevTimeModulus @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SobolevTimeModulus.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.SobolevTrajectoryCalculus @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SobolevTrajectoryCalculus.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.StrongCoefficientContracts @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/StrongCoefficientContracts.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.StrongSobolevRealization @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/StrongSobolevRealization.lean) | 47 | Pending deeper imports |
| `!=!` | [`SingularClosure.TorusSobolev @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/TorusSobolev.lean) | 47 | Pending deeper imports |

## Forced R³ and Galerkin exact-revision dependencies — batch 48

**Batch 48:** At `572fd9e`, 12 exact-revision Lean files were copied and independently matched against pinned upstream text (`!=!`): 11 of the prior 57 direct imports plus one deeper prerequisite. 115 SingularClosure, 15 FDSNR3 and 1 related forced module(s) are now copied at this revision; 53 direct imports remain. Current totals: 1045 copied, 901 statically closed, 144 pending. Full pinned Methboke submodule retained. No new Lean verification.

| Cutout | Local source | Batch | Static import status |
| --- | --- | ---: | --- |
| `!=!` | [`MethbokeAddon.FDSN.TimeBump @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSN/TimeBump.lean) | 48 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.FDSNR3.CompactFrequencyInverse @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/CompactFrequencyInverse.lean) | 48 | Pending deeper imports |
| `!=!` | [`MethbokeAddon.FDSNR3.CompactSchwartz @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/CompactSchwartz.lean) | 48 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.FDSNR3.Contracts @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Contracts.lean) | 48 | Static closure relative to Mathlib |
| `!=!` | [`MethbokeAddon.FDSNR3.CrossingDerivative @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/CrossingDerivative.lean) | 48 | Pending deeper imports |
| `!=!` | [`MethbokeAddon.FDSNR3.Fourier @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Fourier.lean) | 48 | Pending deeper imports |
| `!=!` | [`MethbokeAddon.FDSNR3.JointPacket @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/JointPacket.lean) | 48 | Pending deeper imports |
| `!=!` | [`MethbokeAddon.FDSNR3.Phase @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/Phase.lean) | 48 | Pending deeper imports |
| `!=!` | [`MethbokeAddon.FDSNR3.ResidualSchwartz @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/MethbokeAddon/FDSNR3/ResidualSchwartz.lean) | 48 | Pending deeper imports |
| `!=!` | [`SingularClosure.Contracts @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/Contracts.lean) | 48 | Static closure relative to Mathlib |
| `!=!` | [`SingularClosure.Galerkin @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/Galerkin.lean) | 48 | Pending deeper imports |
| `!=!` | [`SingularClosure.Admission @ 572fd9e`](Methboke/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/Admission.lean) | 48 | Pending deeper imports |

## Current unresolved root import frontier

None. The complete declared project-module graph is present, relative to pinned Mathlib. Compilation and native build integration remain unverified.

## Source roots and reference policy

Keep revision snapshots isolated. Use both `Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material` and its `_vendor` source root in a later authorized integration. Native `active_reference` fields supersede upstream paths for working lookup, but provenance and historical evidence remain intact. Each direct import is native, pinned external Mathlib, or explicitly pending. No root buildability or new Lean verification is asserted. The active `Spine/`, frozen root, Netcup request, dependency lock, provider pin and historical evidence remain unchanged.
