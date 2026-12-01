# Lean cutout — native source workspace

**Static extraction only.** This is an additive source layer for indexed GGH endpoints. It is not part of the active Netcup build and is not a verified theorem package. Original source identities and current working paths are retained in [MANIFEST.json](MANIFEST.json). Every copied source file has been compared with its pinned upstream source by direct retrieved-text equality, without hashing.

## Periodic T³ Ehrenfest progress

- Original Ehrenfest source family: **30/30** modules.
- Directly indexed physical support: **5/5** modules.
- Total source files: **35**, all readback matched.
- Static import closure relative to pinned Mathlib: **5** files; **30** await further non-Mathlib imports.
- Root currently has **21** unresolved non-Mathlib import-frontier modules. The number is not a full transitive dependency count.
- New Lean verification: **0**.

| Local source | Batch | Static import status |
| --- | ---: | --- |
| [`MethbokeAddon.EhrenfestObstruction.CoreAlgebra`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoreAlgebra.lean) | 1 | Static closure relative to Mathlib |
| [`MethbokeAddon.EhrenfestObstruction.ReciprocalThreshold`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReciprocalThreshold.lean) | 1 | Static closure relative to Mathlib |
| [`MethbokeAddon.EhrenfestObstruction.SlabDescent`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SlabDescent.lean) | 1 | Static closure relative to Mathlib |
| [`MethbokeAddon.EhrenfestObstruction.StoppedScalar`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/StoppedScalar.lean) | 1 | Static closure relative to Mathlib |
| [`MethbokeAddon.EhrenfestObstruction.SmallForcingBootstrap`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SmallForcingBootstrap.lean) | 1 | Static closure relative to Mathlib |
| [`MethbokeAddon.EhrenfestObstruction.Definitions`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/Definitions.lean) | 1 | Pending 3 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ReciprocalDrift`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReciprocalDrift.lean) | 1 | Pending 3 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.StoppedFamily`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/StoppedFamily.lean) | 1 | Pending 3 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.SlabSupremum`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SlabSupremum.lean) | 1 | Pending 3 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.CanonicalBarrier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CanonicalBarrier.lean) | 1 | Pending 3 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.EventualEnstrophyBound`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/EventualEnstrophyBound.lean) | 1 | Pending 20 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.DynamicalRoot`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/DynamicalRoot.lean) | 1 | Pending 21 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.Root`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/Root.lean) | 1 | Pending 21 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.CoefficientError`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CoefficientError.lean) | 2 | Pending 1 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.CrossTransport`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CrossTransport.lean) | 2 | Pending 3 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ErrorEquation`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorEquation.lean) | 2 | Pending 10 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ErrorSlabBound`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorSlabBound.lean) | 2 | Pending 12 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.FourierL1`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/FourierL1.lean) | 2 | Pending 2 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ErrorState`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ErrorState.lean) | 2 | Pending 6 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.FourierTail`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/FourierTail.lean) | 2 | Pending 6 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.PhysicalForcing`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PhysicalForcing.lean) | 2 | Pending 3 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.PhysicalReferenceTail`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PhysicalReferenceTail.lean) | 2 | Pending 8 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ProjectedC1`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ProjectedC1.lean) | 2 | Pending 4 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ProjectedReferenceEvolution`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ProjectedReferenceEvolution.lean) | 2 | Pending 6 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.PressureFourier`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/PressureFourier.lean) | 2 | Pending 2 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ReferenceC1Norm`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReferenceC1Norm.lean) | 3 | Pending 7 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.ReferenceCoefficientEvolution`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/ReferenceCoefficientEvolution.lean) | 3 | Pending 2 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.SmoothSobolevNorm`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SmoothSobolevNorm.lean) | 3 | Pending 1 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.SmoothReference`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/SmoothReference.lean) | 3 | Pending 6 frontier imports |
| [`MethbokeAddon.EhrenfestObstruction.CanonicalErrorInequality`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/EhrenfestObstruction/CanonicalErrorInequality.lean) | 3 | Pending 20 frontier imports |
| [`SingularClosure.Galerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/Galerkin.lean) | 3 | Pending 2 frontier imports |
| [`SingularClosure.CanonicalGalerkin`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/CanonicalGalerkin.lean) | 3 | Pending 2 frontier imports |
| [`SingularClosure.EnstrophyInequality`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/EnstrophyInequality.lean) | 3 | Pending 1 frontier imports |
| [`MethbokeAddon.WeakFouriermanB.LocalClassicalUniqueness`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/MethbokeAddon/WeakFouriermanB/LocalClassicalUniqueness.lean) | 3 | Pending 2 frontier imports |
| [`SingularClosure.GalerkinEnergy`](Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material/_vendor/SingularClosure/GalerkinEnergy.lean) | 3 | Pending 1 frontier imports |

## Current unresolved root import frontier

- `MethbokeAddon.WeakFouriermanB.InitialFrontAdmission`
- `MethbokeAddon.WeakFouriermanB.PhysicalEnstrophyEvolution`
- `MethbokeAddon.WeakFouriermanB.PhysicalFourier`
- `MethbokeAddon.WeakFouriermanB.PhysicalNonlinear`
- `MethbokeAddon.WeakFouriermanB.PressureUniqueness`
- `SingularClosure.Admission`
- `SingularClosure.CriticalGalerkin`
- `SingularClosure.EnstrophyAbsorption`
- `SingularClosure.FourierSobolevOperators`
- `SingularClosure.GalerkinAlgebra`
- `SingularClosure.GalerkinGlobal`
- `SingularClosure.GalerkinInvariant`
- `SingularClosure.HighOrderEstimate`
- `SingularClosure.InitialCutoffBounds`
- `SingularClosure.InitialFourier`
- `SingularClosure.LatticeSobolevSummability`
- `SingularClosure.LerayPressure`
- `SingularClosure.PeriodicSobolev`
- `SingularClosure.PhysicalProjection`
- `SingularClosure.SmoothDatumSobolev`
- `SingularClosure.SmoothFourierLaplacian`

## Source roots and reference policy

Keep revision snapshots isolated. For this snapshot preserve both `Methboke/b730e52ca1e4a661a83a09110378db542455097b/Material` (owned modules) and its `_vendor` source root (vendor modules). This is a future integration requirement, not a configured active build. Do not mix conflicting revisions on one search path. Native `active_reference` fields supersede the pinned upstream paths for working source lookup; the original repository, revision, path and historical evidence stay intact. The source family is complete, not the transitive import closure. No cutout root is claimed buildable or Lean verified.

Batches 1–3 copied actual Lean source, then redirected matching index references after readback. The existing `Spine/` stays the active native implementation. Frozen root, active Netcup request, dependency lock, provider pin, and all historical evidence remain unchanged.
