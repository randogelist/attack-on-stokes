# Dirichlet-GRH identity and bridge map

Branch: `langlands-angle`

This map separates theorem identities already isolated by project sources from
new cross-family constructions. It is source classification, not proof
promotion.

## A-Tierable identity adapters

| Compact package field | Project source theorem/root | Meaning |
|---|---|---|
| `primitiveGRH_iff_textbookGRH` | `CayleyGRHStrong.TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS_IFF_GRH` | Primitive-character and all-character Dirichlet GRH are equivalent. |
| `textbookGRH_iff_dirichletLZerosOnLine` | definitional adapter between the two project formulations | Both quantify over every Dirichlet character and every zero in the open critical strip. |
| `dirichletLZerosOnLine_iff_finiteFactorizationGRH` | `FiniteDirichletFactorizationClosure.FINITE_DIRICHLET_FACTORIZATION_GRH_IFF_FRONTIER_PUBLISHED` | Dirichlet zero localization is equivalent to zero localization for finite products with a zero-free correction. |
| `cayleyZeroLoss_iff_primitiveGRH` | `CayleyGRHClosure.GENERALIZED_DIRICHLET_CAYLEY_ZERO_LOSS_IFF_GRH` | Family Cayley zero loss is exactly primitive Dirichlet GRH. |
| `cayleySaturation_iff_primitiveGRH` | `CayleyGRHClosure.GENERALIZED_DIRICHLET_CAYLEY_SATURATION_IFF_GRH` | Family Cayley saturation is exactly primitive Dirichlet GRH. |
| `cayleyUnitEnergy_iff_primitiveGRH` | `CayleyGRHClosure.GENERALIZED_DIRICHLET_CAYLEY_UNIT_ENERGY_PRESERVATION_IFF_GRH` | Unit-state Cayley energy preservation is exactly primitive Dirichlet GRH. |
| `completedPairZeroFree_iff_primitiveGRH` | `CayleyGRHStrong.GENERALIZED_COMPLETED_PAIR_SLIT_THETA_CRITICAL_ZERO_FREE_IFF_GRH` | Completed-pair critical slit zero-freeness is exactly primitive GRH. |
| `completedPairLogDerivativeTotal_iff_primitiveGRH` | `CayleyGRHStrong.GENERALIZED_COMPLETED_PAIR_SLIT_THETA_CRITICAL_LOG_DERIVATIVE_TOTAL_IFF_GRH` | Completed-pair logarithmic-derivative totality is exactly primitive GRH. |
| `completedPairCayleyTotal_iff_primitiveGRH` | `CayleyGRHStrong.GENERALIZED_COMPLETED_PAIR_ACTUAL_CAYLEY_OBSERVABLE_CRITICAL_TOTAL_IFF_GRH` | Actual completed-pair Cayley totality is exactly primitive GRH. |
| `primitiveGRH_to_nativeRH` | `CayleyGRHClosure.GRH_IMPLIES_MATHLIB_RH` | The modulus-one character specializes Dirichlet GRH to ordinary RH. |

## Equivalent descriptions of the open RH-to-GRH frontier

The package does **not** inhabit any item below. It records that they carry the
same remaining content.

| Frontier presentation | Project source theorem/root |
|---|---|
| `generalizedCayleyLift` | `RHToGRHFrontier.RIEMANN_TO_GENERALIZED_CAYLEY_LIFT_IFF_RH_IMPLIES_GRH` |
| `golPhiCrossCayleyTransfer` | `RHToGRHCrossCayley.GOLPHI_TO_GENERALIZED_COMPLETED_PAIR_CAYLEY_TRANSFER_IFF_RH_IMPLIES_GRH` |
| `zetaCrossCayleyTransfer` | `RHToGRHCrossCayley.ZETA_TO_GENERALIZED_COMPLETED_PAIR_CAYLEY_TRANSFER_IFF_RH_IMPLIES_GRH` |
| `firstCompletedLFactorNonzero` | `RHToGRHFirstFactor.FIRST_FACTOR_IFF_RH_IMPLIES_GRH` |
| `fourCompletedLFactorsNonzero` | `RHToGRHCompletedLFactor.COMPLETED_L_FACTORS_NONZERO_IFF_RH_IMPLIES_GRH` |
| first/four-factor identity | `RHToGRHFirstFactor.FIRST_FACTOR_IFF_FOUR_FACTORS` |
| HVR relative/global identity | `HVRRHGRHChainSync.RELATIVE_PROPAGATION_IFF_GLOBAL_PROPAGATION` |
| HVR route to the lift | `HVRGeneralizedCayleyLiftBridge.HVR_RELATIVE_PROPAGATION_IMPLIES_GENERALIZED_CAYLEY_LIFT` with explicit adapters |

## Full candidate route

The compact full-chain object is

```lean
RHDirichletDedekindGrandFullEquivalenceChain A D K F
```

and records

```text
RiemannHypothesis
  ↔ primitive Dirichlet GRH
  ↔ textbook Dirichlet GRH
  ↔ finite Dirichlet-factorization GRH
  ↔ cyclotomic Dedekind RH
  ↔ abelian-over-Q Dedekind RH
  ↔ selected all-field Dedekind RH
  ↔ GRAND_RH_PLUS.
```

## Explicit B-Tier construction obligations

The following are not placed in the A-Tierable identity package:

1. an inhabitant of the RH-to-GRH frontier;
2. finite Dirichlet-factorization GRH iff cyclotomic Dedekind RH, including the
   actual completed cyclotomic zeta factorization and zero-free correction;
3. cyclotomic Dedekind RH iff Dedekind RH for finite abelian extensions of
   `Q`;
4. abelian-over-`Q` Dedekind RH iff the selected all-number-field Dedekind RH
   node;
5. the already isolated Dedekind-to-Grand Cayley transport and reverse
   zero-preserving embedding.

The first obligation has several equivalent project formulations. The middle
three are the new Dedekind-facing mathematical content. The final obligation
is already represented by `DedekindGrandRHBridge` and its strengthening layer.

## Evidence boundary

The compact adapter and route source are prepared only. No assistant-local
Lean, Lake, kernel audit, or hashing was run. The current revision has no
native work pass or final certification for these new modules.
