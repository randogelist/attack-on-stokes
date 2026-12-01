# FDSN–R³ historical submodule readbacks

**Exact source availability only.** Revision: `572fd9ee69a6b641f435cbfb2ef74e034809c583`. Native source root: [`MethbokeHistorical/572fd9e…`](MethbokeHistorical/572fd9ee69a6b641f435cbfb2ef74e034809c583).

## Batch 56

`!=!` **E03 FDSN–R³ historical source readback is complete: 7/7.**

| Module | Previous overlapping transitive blocker count | Direct imports |
| --- | ---: | --- |
| `MethbokeAddon.FDSN.TimePhase` | 5 | `FDSN.Phase`, `FDSN.TimeBump`, two Mathlib modules |
| `MethbokeAddon.FDSNR3.ForwardFourierSmooth` | 4 | `FDSNR3.ParametricFourier` |
| `MethbokeAddon.FDSN.Phase` | 3 | four Mathlib modules |
| `MethbokeAddon.FDSNR3.ForceSeparation` | 3 | `FDSNR3.SpectralGenerator`, `FDSN.ResidualLocality` |
| `MethbokeAddon.FDSNR3.ParametricFourier` | 3 | `FDSNR3.SliceSchwartz`, three Mathlib modules |
| `MethbokeAddon.FDSNR3.Realization` | 3 | `FDSNR3.SliceSchwartz`, `FDSN.JointResidual` |
| `MethbokeAddon.FDSNR3.SchwartzJets` | 3 | `FDSNR3.Contracts`, two Mathlib modules |

All seven sources have exact upstream UTF-8 readback and registered native submodule paths. The pinned full snapshot supplies their deeper project source tree. This closes the E03 **source-readback lane**, not independent copied-source transitive closure, compilation, theorem audit or proof certification.

[Machine-readable register](FDSNR3_SUBMODULE_READBACKS.json) · [Current extraction status](CURRENT_EXTRACTION.md)
