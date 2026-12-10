# Ramanujanse

**Branch:** main · **Tier:** B-Tier · **Primary root:** open

Local research goal: `RAMANUJAN_TO_STRONG_COMMUTATOR_BOUND`.

```text
AX_RAMANUJAN_1_4 (R14)
  -> exists nu > 0, StoppedCommutatorBound nu
```

[Local goal](PROJECT_GOAL.txt) · [Master B-Tier chain](B-Tier.txt) · [Axiom policy](AXIOMS.txt) · [Dependency graph](DEPENDENCY_GRAPH.md)

The [original 547-line derivation](B-Tier-Ramanujan-StrongCommutatorBound.txt) is preserved. The new package follows the existing AX/WA/WX spine convention, with a separate root assembly and supporting lanes.

| Endpoint | Function | Status |
| --- | --- | --- |
| [AX01](Spine/AX01_RAMANUJAN_QUARTER/B-Tier.txt) | Literal Ramanujan quarter-power hypothesis | SELECTED_RESEARCH_HYPOTHESIS |
| [WA01](Spine/WA01_ARITHMETIC_GRAM/B-Tier.txt) | Rankin--Selberg Gram and inverse-channel readout | DERIVED_ON_PAPER |
| [WA02](Spine/WA02_CANONICAL_COMMUTATOR/B-Tier.txt) | Native canonical Galerkin commutator | DERIVED_ON_PAPER_SOURCE_IDENTIFIED |
| [WA03](Spine/WA03_STOPPED_NORMAL_FORM/B-Tier.txt) | Fixed viscosity, reciprocal scale and fixed-level normal form | DERIVED_ON_PAPER |
| [WA04](Spine/WA04_INVARIANT_BARRIER_RECEIVER/B-Tier.txt) | Signed polynomial barrier receiver | DERIVED_ON_PAPER |
| [WX01](Spine/WX01_RAMANUJAN_NATIVE_BARRIER/B-Tier.txt) | Ramanujan-dependent native signed barrier | OPEN_CONSTRUCTION |
| [WA05](Spine/WA05_STRONG_COMMUTATOR_ASSEMBLY/B-Tier.txt) | Literal StrongCommutatorBound assembly | CONDITIONAL_RECEIVER_DERIVED_ON_PAPER |
| [WA06](Spine/WA06_NSE_OBSTRUCTION_COROLLARY/B-Tier.txt) | Historical NSE obstruction receiver | HISTORICAL_RECEIVER_SOURCE_IDENTIFIED |
| [SA01](Spine/SA01_ENERGY_AND_FLUX_RESTRICTIONS/B-Tier.txt) | Energy budget, divergent flux and terminal scaling | DERIVED_ON_PAPER_NECESSARY_ONLY |
| [SA02](Spine/SA02_TRANSFER_NO_GO/B-Tier.txt) | Shear, phase-blind and initial-margin limitations | DERIVED_ON_PAPER |

[Endpoint register](Spine/ENDPOINTS.json) · [Main assembly](Spine/Main/B-Tier.txt) · [Source interface register](SOURCE_INTERFACES.txt)

WA03 is a new paper-level reduction: viscosity and reciprocal scale can both be fixed at one. Divergent cutoff thresholds can be replaced by eventual estimates at each fixed integer level, with the same datum and drift constant. WX01 is the only open substantive mathematical construction in this proposed receiving chain; exact automorphic-family formalization and compatible native dependencies remain separate uncompleted tasks.

R14 is the sole selected conjectural mathematical hypothesis. The package does not assume SSCB or an NSE counterexample. No A-Tierability, native work pass or closed proof is claimed. The global MMSM goal is unchanged.

Observed project revision: `a0cdc576f89907595fe1073f81c7543942264951`. Provider observed: `286f544daf68c3dbb0aba5f3493f105d92157d78`. No new provider pin, Lean sources, CI submission or Lean execution.
