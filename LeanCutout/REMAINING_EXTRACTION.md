# Remaining extraction queue — after Batch 48

**Static source planning only.** Snapshot: `b3c30afc67f7b904f0b6a7635b0dbdbf25950462`. Provider observed: `b98c3977bab14e9e0eaaa5de3a8a1bb664fcf555`; no adopted provider pin. This is a supplemental scheduling index, not a proof status or a replacement for the source manifest.

[Machine-readable queue](REMAINING_EXTRACTION.json) · [Manifest](MANIFEST.json) · [Pending endpoint register](PENDING_ENDPOINTS.json)

## Reconciliation

| Metric | Count |
| --- | ---: |
| Copied / exact text readback | 1045 |
| Statically import-closed copied files | 901 |
| Copied files pending transitive closure | 144 |
| Resolved indexed source identities (copies, submodules, Spine, Mathlib) | 170 |
| Unresolved indexed source records | 2 |
| Missing direct dependency identities | 91 |
| Located in existing exact pinned Methboke gitlink trees | 78 |
| Located in pinned external OpenAI tree, not copied | 10 |
| External AHVR dependency pin unresolved | 3 |

## Work lanes

| Lane | Current direct frontier | Action |
| --- | ---: | --- |
| E01 — OpenAI forced singularity seeds | 10 | M9/M10 external periodic and R3 seed imports; highest independent physical extraction priority. |
| E02 — H12 / SingularClosure | 46 | CH01 and native critical Hilbert/trace adapters; assess exact submodule first, direct-copy only for standalone slice. |
| E03 — FDSN-R3 historical | 7 | Forced R3, spectral packets and realization at the exact 572fd9e pin; submodule-first. |
| E04 — FDSN historical | 9 | Historical 87ab6b4 forced family; preserve exact revision; submodule-first. |
| E05 — FDSN / Ehrenfest primary snapshot | 16 | Primary fb78468 forced and Ehrenfest family; submodule-first and do not infer equality with historical copies. |
| E06 — AHVR external dependency | 3 | Three module names in AHVRPNT path dependency; recover exact source repository/revision before extraction. |

**Scheduling:** E01 physical extraction first. E02–E05 submodule-first: do not copy all missing imports merely to duplicate existing exact snapshots; continue a separate copy lane only if a self-contained cutout is needed. E06 and the two unresolved source records are provenance-recovery tasks, not ordinary copy work. Within a lane the order below is by current transitive dependency impact, then direct impact. Impact counts overlap; deeper imports may appear.

## Unresolved theorem source records

| ID | Declaration | Blocker |
| --- | --- | --- |
| C1 | `equivalence_iff_obstruction_transfer` | LIBRARY_REDUCTION_CANDIDATE_EXACT_PUBLISHED_PIN_NOT_ESTABLISHED |
| C2 | `Emperor.ANALYTICAL_EMPORER_IDENTITY` | EXACT_REPOSITORY_REVISION_SOURCE_NOT_RECOVERED |

## Exact dependency lists

### E01 — OpenAI forced singularity seeds (10)

M9/M10 external periodic and R3 seed imports; highest independent physical extraction priority.

Consumer/indexed revision: `f9e8bc5b38b6e212696e8a30e3e91517af887bbd`. No existing matching submodule.

| Missing import | Copied files transitively blocked | Exact upstream source path |
| --- | ---: | --- |
| `NavierStokes.R3.ActualCandidate` | 2 | `NavierStokes/R3/ActualCandidate.lean` |
| `NavierStokes.R3.CandidateBreakdown` | 2 | `NavierStokes/R3/CandidateBreakdown.lean` |
| `NavierStokes.R3.IntegratedDissipation` | 2 | `NavierStokes/R3/IntegratedDissipation.lean` |
| `NavierStokes.R3.ViscosityScaling` | 2 | `NavierStokes/R3/ViscosityScaling.lean` |
| `NavierStokes.CandidateConsequences` | 1 | `NavierStokes/CandidateConsequences.lean` |
| `NavierStokes.PeriodicPaperScalingSupport` | 1 | `NavierStokes/PeriodicPaperScalingSupport.lean` |
| `NavierStokes.PeriodicPaperSupport` | 1 | `NavierStokes/PeriodicPaperSupport.lean` |
| `NavierStokes.PeriodicViscosity` | 1 | `NavierStokes/PeriodicViscosity.lean` |
| `NavierStokes.PeriodizePDE` | 1 | `NavierStokes/PeriodizePDE.lean` |
| `NavierStokes.R3.ParabolicScaling` | 1 | `NavierStokes/R3/ParabolicScaling.lean` |

### E02 — H12 / SingularClosure (46)

CH01 and native critical Hilbert/trace adapters; assess exact submodule first, direct-copy only for standalone slice.

Consumer/indexed revision: `572fd9ee69a6b641f435cbfb2ef74e034809c583`. Existing gitlink: `LeanCutout/MethbokeHistorical/572fd9ee69a6b641f435cbfb2ef74e034809c583`.

| Missing import | Copied files transitively blocked | Exact upstream source path |
| --- | ---: | --- |
| `SingularClosure.SixChannels` | 99 | `Material/_vendor/SingularClosure/SixChannels.lean` |
| `SingularClosure.PhysicalParseval` | 79 | `Material/_vendor/SingularClosure/PhysicalParseval.lean` |
| `SingularClosure.PeriodicCover` | 58 | `Material/_vendor/SingularClosure/PeriodicCover.lean` |
| `SingularClosure.FourierIntegral` | 50 | `Material/_vendor/SingularClosure/FourierIntegral.lean` |
| `SingularClosure.FourierPressure` | 30 | `Material/_vendor/SingularClosure/FourierPressure.lean` |
| `SingularClosure.GalerkinTimeDerivative` | 26 | `Material/_vendor/SingularClosure/GalerkinTimeDerivative.lean` |
| `SingularClosure.SmoothSixOrthogonal` | 21 | `Material/_vendor/SingularClosure/SmoothSixOrthogonal.lean` |
| `SingularClosure.SobolevLimitBounds` | 18 | `Material/_vendor/SingularClosure/SobolevLimitBounds.lean` |
| `SingularClosure.HighOrderEstimate` | 15 | `Material/_vendor/SingularClosure/HighOrderEstimate.lean` |
| `SingularClosure.CoordinateAverageOrthogonal` | 15 | `Material/_vendor/SingularClosure/CoordinateAverageOrthogonal.lean` |
| `SingularClosure.PhysicalEnstrophy` | 15 | `Material/_vendor/SingularClosure/PhysicalEnstrophy.lean` |
| `SingularClosure.CanonicalRhsSobolev` | 14 | `Material/_vendor/SingularClosure/CanonicalRhsSobolev.lean` |
| `SingularClosure.FourierSobolevOperators` | 14 | `Material/_vendor/SingularClosure/FourierSobolevOperators.lean` |
| `SingularClosure.InfiniteScalarProduct` | 14 | `Material/_vendor/SingularClosure/InfiniteScalarProduct.lean` |
| `SingularClosure.SobolevPressure` | 14 | `Material/_vendor/SingularClosure/SobolevPressure.lean` |
| `SingularClosure.CriticalLimitEquation` | 10 | `Material/_vendor/SingularClosure/CriticalLimitEquation.lean` |
| `SingularClosure.GalerkinCoefficientCompactness` | 10 | `Material/_vendor/SingularClosure/GalerkinCoefficientCompactness.lean` |
| `SingularClosure.GalerkinInvariant` | 10 | `Material/_vendor/SingularClosure/GalerkinInvariant.lean` |
| `SingularClosure.CriticalPositiveTimeEnergy` | 8 | `Material/_vendor/SingularClosure/CriticalPositiveTimeEnergy.lean` |
| `SingularClosure.CriticalPositiveTimeSeed` | 8 | `Material/_vendor/SingularClosure/CriticalPositiveTimeSeed.lean` |
| `SingularClosure.SobolevCoefficientCalculus` | 8 | `Material/_vendor/SingularClosure/SobolevCoefficientCalculus.lean` |
| `SingularClosure.CountableCompactExtraction` | 7 | `Material/_vendor/SingularClosure/CountableCompactExtraction.lean` |
| `SingularClosure.CriticalLimitUniform` | 6 | `Material/_vendor/SingularClosure/CriticalLimitUniform.lean` |
| `SingularClosure.CriticalQuantitative` | 6 | `Material/_vendor/SingularClosure/CriticalQuantitative.lean` |
| `SingularClosure.CriticalSmoothParseval` | 6 | `Material/_vendor/SingularClosure/CriticalSmoothParseval.lean` |
| `SingularClosure.CriticalTrace` | 6 | `Material/_vendor/SingularClosure/CriticalTrace.lean` |
| `SingularClosure.CriticalTraceFourier` | 6 | `Material/_vendor/SingularClosure/CriticalTraceFourier.lean` |
| `SingularClosure.CriticalTraceTail` | 6 | `Material/_vendor/SingularClosure/CriticalTraceTail.lean` |
| `SingularClosure.SobolevTimeL2Compactness` | 6 | `Material/_vendor/SingularClosure/SobolevTimeL2Compactness.lean` |
| `SingularClosure.CriticalSerrinTime` | 5 | `Material/_vendor/SingularClosure/CriticalSerrinTime.lean` |
| `SingularClosure.Ax6ExactBudget` | 5 | `Material/_vendor/SingularClosure/Ax6ExactBudget.lean` |
| `SingularClosure.CriticalDissipation` | 5 | `Material/_vendor/SingularClosure/CriticalDissipation.lean` |
| `SingularClosure.CriticalInitialEnergy` | 5 | `Material/_vendor/SingularClosure/CriticalInitialEnergy.lean` |
| `SingularClosure.CriticalInvariant` | 5 | `Material/_vendor/SingularClosure/CriticalInvariant.lean` |
| `SingularClosure.CriticalAdmissibleTimes` | 3 | `Material/_vendor/SingularClosure/CriticalAdmissibleTimes.lean` |
| `SingularClosure.CriticalGradientEnergyBound` | 3 | `Material/_vendor/SingularClosure/CriticalGradientEnergyBound.lean` |
| `SingularClosure.CriticalGradientL2Measurable` | 3 | `Material/_vendor/SingularClosure/CriticalGradientL2Measurable.lean` |
| `SingularClosure.CriticalLocalUniqueness` | 3 | `Material/_vendor/SingularClosure/CriticalLocalUniqueness.lean` |
| `SingularClosure.CriticalPhysicalLpZero` | 3 | `Material/_vendor/SingularClosure/CriticalPhysicalLpZero.lean` |
| `SingularClosure.CriticalRelativeEnergyIntegrable` | 3 | `Material/_vendor/SingularClosure/CriticalRelativeEnergyIntegrable.lean` |
| `SingularClosure.CriticalRelativeEnergyTransport` | 3 | `Material/_vendor/SingularClosure/CriticalRelativeEnergyTransport.lean` |
| `SingularClosure.CriticalRoughTransport` | 3 | `Material/_vendor/SingularClosure/CriticalRoughTransport.lean` |
| `SingularClosure.CriticalSmoothLpContinuity` | 3 | `Material/_vendor/SingularClosure/CriticalSmoothLpContinuity.lean` |
| `SingularClosure.CriticalStrongLerayHopfEnergy` | 3 | `Material/_vendor/SingularClosure/CriticalStrongLerayHopfEnergy.lean` |
| `SingularClosure.GalerkinGlobal` | 3 | `Material/_vendor/SingularClosure/GalerkinGlobal.lean` |
| `SingularClosure.UniformStrongBounds` | 3 | `Material/_vendor/SingularClosure/UniformStrongBounds.lean` |

### E03 — FDSN-R3 historical (7)

Forced R3, spectral packets and realization at the exact 572fd9e pin; submodule-first.

Consumer/indexed revision: `572fd9ee69a6b641f435cbfb2ef74e034809c583`. Existing gitlink: `LeanCutout/MethbokeHistorical/572fd9ee69a6b641f435cbfb2ef74e034809c583`.

| Missing import | Copied files transitively blocked | Exact upstream source path |
| --- | ---: | --- |
| `MethbokeAddon.FDSN.TimePhase` | 5 | `Material/MethbokeAddon/FDSN/TimePhase.lean` |
| `MethbokeAddon.FDSNR3.ForwardFourierSmooth` | 4 | `Material/MethbokeAddon/FDSNR3/ForwardFourierSmooth.lean` |
| `MethbokeAddon.FDSN.Phase` | 3 | `Material/MethbokeAddon/FDSN/Phase.lean` |
| `MethbokeAddon.FDSNR3.ForceSeparation` | 3 | `Material/MethbokeAddon/FDSNR3/ForceSeparation.lean` |
| `MethbokeAddon.FDSNR3.ParametricFourier` | 3 | `Material/MethbokeAddon/FDSNR3/ParametricFourier.lean` |
| `MethbokeAddon.FDSNR3.Realization` | 3 | `Material/MethbokeAddon/FDSNR3/Realization.lean` |
| `MethbokeAddon.FDSNR3.SchwartzJets` | 3 | `Material/MethbokeAddon/FDSNR3/SchwartzJets.lean` |

### E04 — FDSN historical (9)

Historical 87ab6b4 forced family; preserve exact revision; submodule-first.

Consumer/indexed revision: `87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef`. Existing gitlink: `LeanCutout/MethbokeHistorical/87ab6b4cfc4a81a1fb6c8e37bb6d5caf3972b1ef`.

| Missing import | Copied files transitively blocked | Exact upstream source path |
| --- | ---: | --- |
| `MethbokeAddon.FDSN.FamilyContracts` | 2 | `Material/MethbokeAddon/FDSN/FamilyContracts.lean` |
| `MethbokeAddon.FDSN.FamilySmallness` | 2 | `Material/MethbokeAddon/FDSN/FamilySmallness.lean` |
| `MethbokeAddon.FDSN.LocalizedFront` | 2 | `Material/MethbokeAddon/FDSN/LocalizedFront.lean` |
| `MethbokeAddon.FDSN.LocalizedResidual` | 2 | `Material/MethbokeAddon/FDSN/LocalizedResidual.lean` |
| `MethbokeAddon.EhrenfestObstruction.CrossTransport` | 1 | `Material/MethbokeAddon/EhrenfestObstruction/CrossTransport.lean` |
| `MethbokeAddon.FDSN.ActiveTriad` | 1 | `Material/MethbokeAddon/FDSN/ActiveTriad.lean` |
| `MethbokeAddon.FDSN.LocalizedForceSeparation` | 1 | `Material/MethbokeAddon/FDSN/LocalizedForceSeparation.lean` |
| `MethbokeAddon.FDSN.LocalizedPairSeparation` | 1 | `Material/MethbokeAddon/FDSN/LocalizedPairSeparation.lean` |
| `MethbokeAddon.FeffermanFamily.LocalDifferential` | 1 | `Material/MethbokeAddon/FeffermanFamily/LocalDifferential.lean` |

### E05 — FDSN / Ehrenfest primary snapshot (16)

Primary fb78468 forced and Ehrenfest family; submodule-first and do not infer equality with historical copies.

Consumer/indexed revision: `fb78468d9a9e3b6586b06b3461d485a4127a37e3`. Existing gitlink: `LeanCutout/MethbokeFull`.

| Missing import | Copied files transitively blocked | Exact upstream source path |
| --- | ---: | --- |
| `MethbokeAddon.FDSN.FamilyContracts` | 2 | `Material/MethbokeAddon/FDSN/FamilyContracts.lean` |
| `MethbokeAddon.FDSN.FamilySmallness` | 2 | `Material/MethbokeAddon/FDSN/FamilySmallness.lean` |
| `MethbokeAddon.FDSN.LocalizedFront` | 2 | `Material/MethbokeAddon/FDSN/LocalizedFront.lean` |
| `MethbokeAddon.FDSN.LocalizedResidual` | 2 | `Material/MethbokeAddon/FDSN/LocalizedResidual.lean` |
| `MethbokeAddon.EhrenfestObstruction.CrossTransport` | 1 | `Material/MethbokeAddon/EhrenfestObstruction/CrossTransport.lean` |
| `MethbokeAddon.FDSN.ActiveTriad` | 1 | `Material/MethbokeAddon/FDSN/ActiveTriad.lean` |
| `MethbokeAddon.FDSN.LocalizedForceSeparation` | 1 | `Material/MethbokeAddon/FDSN/LocalizedForceSeparation.lean` |
| `MethbokeAddon.FDSN.LocalizedPairSeparation` | 1 | `Material/MethbokeAddon/FDSN/LocalizedPairSeparation.lean` |
| `MethbokeAddon.FDSN.TimeBump` | 1 | `Material/MethbokeAddon/FDSN/TimeBump.lean` |
| `MethbokeAddon.FDSNR3.CorrectionAdmission` | 1 | `Material/MethbokeAddon/FDSNR3/CorrectionAdmission.lean` |
| `MethbokeAddon.FDSNR3.CrossingTimePhase` | 1 | `Material/MethbokeAddon/FDSNR3/CrossingTimePhase.lean` |
| `MethbokeAddon.FDSNR3.FrequencyCutoff` | 1 | `Material/MethbokeAddon/FDSNR3/FrequencyCutoff.lean` |
| `MethbokeAddon.FDSNR3.LocalizedSeed` | 1 | `Material/MethbokeAddon/FDSNR3/LocalizedSeed.lean` |
| `MethbokeAddon.FDSNR3.PhysicalFamily` | 1 | `Material/MethbokeAddon/FDSNR3/PhysicalFamily.lean` |
| `MethbokeAddon.FDSNR3.TranslationRigidity` | 1 | `Material/MethbokeAddon/FDSNR3/TranslationRigidity.lean` |
| `MethbokeAddon.FeffermanFamily.LocalDifferential` | 1 | `Material/MethbokeAddon/FeffermanFamily/LocalDifferential.lean` |

### E06 — AHVR external dependency (3)

Three module names in AHVRPNT path dependency; recover exact source repository/revision before extraction.

Consumer/indexed revision: `03d04eadf1a3f54943ee2020a54492f552deaab7`. External dependency revision is unknown.

| Missing import | Copied files transitively blocked | Exact upstream source path |
| --- | ---: | --- |
| `AHVRAssembly` | 10 | Exact dependency pin missing |
| `AHVRCharacter` | 10 | Exact dependency pin missing |
| `AHVRBuild` | 7 | Exact dependency pin missing |

## Do not reopen these recorded closed slices

| Source revision | Static closure |
| --- | ---: |
| randogelist/Methboke `b730e52` | 253/253 |
| randogelist/Methlib `96033dd` | 257/257 |
| randogelist/Methlib `f70d495` | 256/256 |
| randogelist/Hilber-Vector-Resolvent-Theory `29249c8` | 113/113 |
| randogelist/ISING_CRITICALITY `ba79cd9` | 2/2 |
| randogelist/Mathbook `24ba524` | 1/1 |
| randogelist/QUASIQUASI-RIEMANN-HYPOTHESIS `ae2d140` | 5/5 |

The closure counts are specific to the recorded slices and relative to their pinned foundation; they are not whole-repository buildability. The 78 submodule paths are confirmed present at the exact upstream revisions, but new full-source text readback and dependency closure remain to be assessed before promoting references. Existing indexed submodule records are unchanged. No new proof verification, provider adoption, hash computation, Lean execution, or build integration.
