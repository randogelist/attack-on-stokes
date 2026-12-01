# H12 / SingularClosure submodule readbacks

**Exact source availability only.** Revision: `572fd9ee69a6b641f435cbfb2ef74e034809c583`. Native source root: [`MethbokeHistorical/572fd9e…`](MethbokeHistorical/572fd9ee69a6b641f435cbfb2ef74e034809c583).

## Batch 50

`!=!` Eight highest-impact E02 sources have exact upstream UTF-8 readback and registered native submodule paths. No Lean compilation or theorem audit was performed.

| Module | Previous overlapping transitive blocker count | Direct imports |
| --- | ---: | --- |
| `SingularClosure.SixChannels` | 99 | `Mathlib` |
| `SingularClosure.PhysicalParseval` | 79 | `FourierIntegral`, `PhysicalProjection` |
| `SingularClosure.PeriodicCover` | 58 | `PhysicalEnstrophy` |
| `SingularClosure.FourierIntegral` | 50 | `PhysicalEnstrophy` |
| `SingularClosure.FourierPressure` | 30 | `FourierIntegral`, `PhysicalProjection`, `GalerkinReality`, `LerayPressure` |
| `SingularClosure.GalerkinTimeDerivative` | 26 | `LerayL2Contraction`, `InitialCutoffBounds` |
| `SingularClosure.SmoothSixOrthogonal` | 21 | `SmoothSixProjectionAlgebra` |
| `SingularClosure.SobolevLimitBounds` | 18 | `TorusSobolev` |

## Batch 51

`!=!` Seven additional high-order, pressure, physical-energy and coordinate-average sources have exact source readback and native submodule references.

| Module | Previous overlapping transitive blocker count | Direct imports |
| --- | ---: | --- |
| `SingularClosure.HighOrderEstimate` | 15 | `HighOrderProduct`, `HighOrderGalerkin` |
| `SingularClosure.CoordinateAverageOrthogonal` | 15 | `CoordinateAverage`, `PhysicalEnstrophy` |
| `SingularClosure.PhysicalEnstrophy` | 15 | `Admission`, `PhysicalChannels` |
| `SingularClosure.CanonicalRhsSobolev` | 14 | `FourierLimitEquation`, `HighOrderTimeModulus`, `SobolevCoefficientCalculus` |
| `SingularClosure.FourierSobolevOperators` | 14 | `TorusGalerkinSobolev`, `LerayL2Contraction` |
| `SingularClosure.InfiniteScalarProduct` | 14 | `HighOrderProduct` |
| `SingularClosure.SobolevPressure` | 14 | `InfiniteFourierPressure`, `FourierSobolevOperators`, `SobolevSpacetimeSmooth`, `FourierSobolevRhs` |

E02 progress: **15/46 source records read back; 31 remain.** The blocker counts overlap and must not be added as independent closure gains.

[Machine-readable register](H12_SUBMODULE_READBACKS.json) · [Current extraction status](CURRENT_EXTRACTION.md)
