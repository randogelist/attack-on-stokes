# Links

**Branch:** main  
**Parent:** KINGS_THEOREM  
**Identity namespace:** `Li_01`, `Li_02`, …, `Li_120`  
**Status:** B-Tier analytical index; no native verification.

Links is the user-named companion package for King's GP/HVR/BKQR/Herglotz representation and spectral arithmetic duality. The Li identifiers are canonical package index labels; KH identifiers remain provenance aliases in the unchanged donor proofs. This is separate from the KX spine and ROYAL_COURT_IDENTITIES.

| Identity | Name | Previous node | Requires |
| --- | --- | --- | --- |
| [Li_01](Li_01_DIRICHLET_DEFORMATION/B-Tier.txt) | DIRICHLET_DEFORMATION | KH01 | FDSP_2 definitions |
| [Li_02](Li_02_GP_HVR/B-Tier.txt) | GP_HVR | KH02 | Li_01 |
| [Li_03](Li_03_BKQR_HANKEL/B-Tier.txt) | BKQR_HANKEL | KH03 | Li_02 |
| [Li_04](Li_04_HERGLOTZ_INVERSE/B-Tier.txt) | HERGLOTZ_INVERSE | KH04 | Li_02 |
| [Li_05](Li_05_PRIMITIVE_CHARACTER_BLOCKS/B-Tier.txt) | PRIMITIVE_CHARACTER_BLOCKS | KH05 | Li_01, Li_02, Li_03, Li_04 |
| [Li_06](Li_06_CUTOFF_CONVERGENCE/B-Tier.txt) | CUTOFF_CONVERGENCE | KH06 | Li_02, Li_03, Li_04 |
| [Li_07](Li_07_FOURFOLD_ASSEMBLY/B-Tier.txt) | FOURFOLD_ASSEMBLY | KH07 | Li_01, Li_02, Li_03, Li_04, Li_05, Li_06 |
| [Li_08](Li_08_COEFFICIENT_SUPPORT_RANK/B-Tier.txt) | COEFFICIENT_SUPPORT_RANK | KH08 | Li_07 |
| [Li_09](Li_09_FINITE_BKQR_HERGLOTZ/B-Tier.txt) | FINITE_BKQR_HERGLOTZ | KH09 | Li_03, Li_04, Li_08 |
| [Li_10](Li_10_MASTER_V16_MARKED_PROFILE/B-Tier.txt) | MASTER_V16_MARKED_PROFILE | KH10 | Li_09 |
| [Li_11](Li_11_SPECTRAL_COUNTING_DUALITY/B-Tier.txt) | SPECTRAL_COUNTING_DUALITY | KH11 | Li_08 |
| [Li_12](Li_12_CHALLENGER_SPECIALISATIONS/B-Tier.txt) | CHALLENGER_SPECIALISATIONS | KH12 | Li_08, Li_11 |

## Roots and source provenance

- `KINGS_GP_HVR_BKQR_HERGLOTZ`: [original derivation](../KINGS_THEOREM/KINGS_GP_HVR_BKQR_HERGLOTZ/B-Tier.md), Li_01–Li_07.
- `KINGS_SPECTRAL_ARITHMETIC_DUALITY`: [strengthened derivation](../KINGS_THEOREM/KINGS_GP_HVR_BKQR_HERGLOTZ/SPECTRAL_ARITHMETIC_DUALITY.md), Li_08–Li_12.

The original theorem has a source-bound work receipt; it does not certify Links. Li_07 and Li_10 provide representation interfaces, not the unresolved AHVR sector identifications. Li_12 records equivalences/reformulations, not proofs of the Challenger conjectures. No new formal theorem, compiler submission, evidence promotion or project goal change is claimed.

## King–Master merge: Li_13–Li_17

[Exact positive-moment merge](MASTER_MERGE.md) · [prepared Master receiver](../../../sieg-und-heil/MasterPackage/KingsLinksMasterMerge_uncompiled.lean).

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_13](Li_13_BOUNDED_MASTER_READOUT/B-Tier.txt) | BOUNDED_MASTER_READOUT | Li_04, Li_08 |
| [Li_14](Li_14_TRUE_MOMENT_TRANSPORT/B-Tier.txt) | TRUE_MOMENT_TRANSPORT | Li_06, Li_13 |
| [Li_15](Li_15_MASTER_SECTOR_MERGE/B-Tier.txt) | MASTER_SECTOR_MERGE | Li_12, Li_14 |
| [Li_16](Li_16_SINGLE_POSITIVE_HERGLOTZ_PROBE/B-Tier.txt) | SINGLE_POSITIVE_HERGLOTZ_PROBE | Li_14, Li_15 |
| [Li_17](Li_17_KINGS_LINKS_MASTER_ASSEMBLY/B-Tier.txt) | KINGS_LINKS_MASTER_ASSEMBLY | Li_07, Li_09, Li_10, Li_15, Li_16 |

The merge uses literal V39/V40 coordinates. It provides exact representation equivalences, not the truth of the Master law. The formal receiver and exact King instantiation are not native-verified.

## King–Master obstruction: Li_18–Li_21

[Digit-gap and same-field obstruction](DIGIT_OBSTRUCTION.md). Exact scalar lower bounds, cluster tomography, and field-preserving finite digit edits. No Master or Challenger proof is asserted.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_18](Li_18_SINGLE_DIGIT_GAP/B-Tier.txt) | SINGLE_DIGIT_GAP | Li_01, Li_16, Li_17 |
| [Li_19](Li_19_PERSISTENT_SECTOR_FLOORS/B-Tier.txt) | PERSISTENT_SECTOR_FLOORS | Li_15, Li_16 |
| [Li_20](Li_20_COMPACT_DEFECT_SPECTRUM/B-Tier.txt) | COMPACT_DEFECT_SPECTRUM | Li_18, Li_04 |
| [Li_21](Li_21_SAME_FIELD_OBSTRUCTION/B-Tier.txt) | SAME_FIELD_OBSTRUCTION | Li_18, Li_20 |

## Universal RH: Li_22–Li_26

[Actual completed-L Cayley criterion](UNIVERSAL_RH.md) recovers the undeformed Dirichlet coefficients, identifies the exact horizontal zero defect and supplies explicit prime-kernel Taylor coefficients. The subexponential-growth bound and universal analytic coverage remain open. No Universal RH proof is asserted.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_22](Li_22_EXACT_L_SERIES_UNDEFORMATION/B-Tier.txt) | EXACT_L_SERIES_UNDEFORMATION | Li_01, Li_04, Li_21 |
| [Li_23](Li_23_CAYLEY_GROWTH_ZERO_DEFECT/B-Tier.txt) | CAYLEY_GROWTH_ZERO_DEFECT | Li_22 |
| [Li_24](Li_24_LOG_DERIVATIVE_TOEPLITZ_CRITERION/B-Tier.txt) | LOG_DERIVATIVE_TOEPLITZ_CRITERION | Li_23 |
| [Li_25](Li_25_PRIME_KERNEL_SUBEXPONENTIAL/B-Tier.txt) | PRIME_KERNEL_SUBEXPONENTIAL | Li_22, Li_23, Li_24 |
| [Li_26](Li_26_UNIVERSAL_RH_ANALYTIC_FRONTIER/B-Tier.txt) | UNIVERSAL_RH_ANALYTIC_FRONTIER | Li_19, Li_23, Li_24, Li_25 |

## URH Riesz–Laguerre strengthening: Li_27–Li_31

[King-weighted Riesz and Laguerre energy chain](URH_RIESZ_LAGUERRE.md). Exact pole invariance, zero-abscissa energy threshold, positive block energy and Hilbert-space readout. The fixed-character starting energy at sigma=1 is unconditional using classical PNT; the critical-energy provider and universal coverage remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_27](Li_27_KING_LOG_DERIVATIVE_POLE_INVARIANCE/B-Tier.txt) | KING_LOG_DERIVATIVE_POLE_INVARIANCE | Li_22, Li_23, Li_25 |
| [Li_28](Li_28_RIESZ_ZERO_ABSCISSA_THRESHOLD/B-Tier.txt) | RIESZ_ZERO_ABSCISSA_THRESHOLD | Li_27 |
| [Li_29](Li_29_POSITIVE_BLOCK_ENERGY_DEFECT/B-Tier.txt) | POSITIVE_BLOCK_ENERGY_DEFECT | Li_28 |
| [Li_30](Li_30_LAGUERRE_HILBERT_ENERGY/B-Tier.txt) | LAGUERRE_HILBERT_ENERGY | Li_28, Li_29 |
| [Li_31](Li_31_URH_UNCONDITIONAL_START_AND_FRONTIER/B-Tier.txt) | URH_UNCONDITIONAL_START_AND_FRONTIER | Li_23, Li_27, Li_28, Li_29, Li_30 |

## URH critical Gram strengthening: Li_32–Li_36

[Critical Gram chain](URH_CRITICAL_GRAM.md) establishes the smoothed zero expansion, exact boundary energy, explicit prime Gram kernel and unconditional diagonal asymptotic. The varying-conductor average is unconditional; fixed-modulus cancellation and universal analytic coverage remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_32](Li_32_SMOOTHED_ZERO_EXPANSION/B-Tier.txt) | SMOOTHED_ZERO_EXPANSION | Li_27, Li_28 |
| [Li_33](Li_33_SHARP_CRITICAL_ENERGY/B-Tier.txt) | SHARP_CRITICAL_ENERGY | Li_28, Li_29, Li_30, Li_32 |
| [Li_34](Li_34_CRITICAL_PRIME_GRAM_KERNEL/B-Tier.txt) | CRITICAL_PRIME_GRAM_KERNEL | Li_28, Li_33 |
| [Li_35](Li_35_DIRICHLET_DIAGONAL_CANCELLATION/B-Tier.txt) | DIRICHLET_DIAGONAL_CANCELLATION | Li_33, Li_34 |
| [Li_36](Li_36_FIXED_MODULUS_CRITICAL_VARIANCE/B-Tier.txt) | FIXED_MODULUS_CRITICAL_VARIANCE | Li_33, Li_34, Li_35 |

## URH compact prime-window strengthening: Li_37–Li_41

[Local prime-window chain](URH_LOCAL_PRIME_WINDOW.md) gives the rational Fourier Gram multiplier, localized Sobolev criterion, exact single B-spline test, prime-square correction, and unconditional large-sieve conductor average. The fixed-character window bound and universal coverage remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_37](Li_37_LOGARITHMIC_FOURIER_GRAM/B-Tier.txt) | LOGARITHMIC_FOURIER_GRAM | Li_34 |
| [Li_38](Li_38_LOCAL_NEGATIVE_SOBOLEV_CRITERION/B-Tier.txt) | LOCAL_NEGATIVE_SOBOLEV_CRITERION | Li_33, Li_37 |
| [Li_39](Li_39_COMPACT_BSPLINE_ZERO_EXCLUSION/B-Tier.txt) | COMPACT_BSPLINE_ZERO_EXCLUSION | Li_27, Li_32, Li_38 |
| [Li_40](Li_40_PRIME_ONLY_WINDOW_REDUCTION/B-Tier.txt) | PRIME_ONLY_WINDOW_REDUCTION | Li_39 |
| [Li_41](Li_41_LARGE_SIEVE_LOCAL_VARIANCE/B-Tier.txt) | LARGE_SIEVE_LOCAL_VARIANCE | Li_36, Li_39, Li_40 |

## URH fixed-band strengthening: Li_42–Li_46

[Fixed-band spectral chain](URH_FIXED_BAND.md) reuses the shared Li_37–Li_41 local-window donor and derives the tapered finite spectral energy, exact zero-defect exponent in any bounded frequency interval, unconditional prefix-tail and finite-horizon estimates, and the open fixed-character bound.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_42](Li_42_FINITE_TAPERED_SPECTRAL_ENERGY/B-Tier.txt) | FINITE_TAPERED_SPECTRAL_ENERGY | Li_33, Li_37, Li_38 |
| [Li_43](Li_43_FIXED_BAND_ZERO_ABSCISSA/B-Tier.txt) | FIXED_BAND_ZERO_ABSCISSA | Li_28, Li_32, Li_42 |
| [Li_44](Li_44_DIRICHLET_PREFIX_HIGH_FREQUENCY_TAIL/B-Tier.txt) | DIRICHLET_PREFIX_HIGH_FREQUENCY_TAIL | Li_37, Li_38, Li_42 |
| [Li_45](Li_45_DYADIC_CONDUCTOR_LARGE_SIEVE_HORIZON/B-Tier.txt) | DYADIC_CONDUCTOR_LARGE_SIEVE_HORIZON | Li_35, Li_41, Li_42 |
| [Li_46](Li_46_FIXED_BAND_ARITHMETIC_FRONTIER/B-Tier.txt) | FIXED_BAND_ARITHMETIC_FRONTIER | Li_43, Li_44, Li_45 |

## URH centered Vaughan strengthening: Li_47–Li_52

[Centered long-prime chain](URH_CENTERED_VAUGHAN.md) uses the actual Mobius–Mangoldt convolution, exact two-moment principal centering, unconditional short-divisor and higher-prime-power removal, and a prime-only long-factor zero-defect criterion. The genuine fixed-character bilinear cancellation and universal analytic coverage remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_47](Li_47_GENUINE_VAUGHAN_TYPE_I_REMOVAL/B-Tier.txt) | GENUINE_VAUGHAN_TYPE_I_REMOVAL | Li_39, Li_40, Li_46 |
| [Li_48](Li_48_TWO_MOMENT_PRINCIPAL_MOLLIFIER/B-Tier.txt) | TWO_MOMENT_PRINCIPAL_MOLLIFIER | Li_47 |
| [Li_49](Li_49_EXACT_PRINCIPAL_CENTERED_TYPE_I/B-Tier.txt) | EXACT_PRINCIPAL_CENTERED_TYPE_I | Li_47, Li_48 |
| [Li_50](Li_50_LONG_PRIME_ONLY_BILINEAR_REDUCTION/B-Tier.txt) | LONG_PRIME_ONLY_BILINEAR_REDUCTION | Li_39, Li_40, Li_49 |
| [Li_51](Li_51_LONG_PRIME_CONTINUOUS_CENTERING/B-Tier.txt) | LONG_PRIME_CONTINUOUS_CENTERING | Li_48, Li_49, Li_50 |
| [Li_52](Li_52_COFINAL_LONG_FACTOR_ZERO_DEFECT/B-Tier.txt) | COFINAL_LONG_FACTOR_ZERO_DEFECT | Li_32, Li_39, Li_50, Li_51 |

## URH Gevrey prime localization: Li_53–Li_57

[Thin long-prime chain](URH_GEVREY_PRIME_LOCALIZATION.md) derives a pole-faithful compact Gevrey window, exponentially accurate periodic summation, unconditional restriction to thin factor ranges and exact fixed-mollifier pole retention. The actual residual prime cancellation and universal analytic coverage remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_53](Li_53_POLE_FAITHFUL_GEVREY_WINDOW/B-Tier.txt) | POLE_FAITHFUL_GEVREY_WINDOW | Li_32, Li_39, Li_52 |
| [Li_54](Li_54_EXPONENTIAL_PERIODIC_QUADRATURE/B-Tier.txt) | EXPONENTIAL_PERIODIC_QUADRATURE | Li_48, Li_49, Li_53 |
| [Li_55](Li_55_THIN_LONG_PRIME_LOCALIZATION/B-Tier.txt) | THIN_LONG_PRIME_LOCALIZATION | Li_50, Li_51, Li_54 |
| [Li_56](Li_56_COFINAL_THIN_FACTOR_DEFECT/B-Tier.txt) | COFINAL_THIN_FACTOR_DEFECT | Li_52, Li_53, Li_55 |
| [Li_57](Li_57_FINITE_MOLLIFIER_POLE_RETENTION/B-Tier.txt) | FINITE_MOLLIFIER_POLE_RETENTION | Li_27, Li_48, Li_55, Li_56 |

## URH dilation filter strengthening: Li_58–Li_62

[Finite dilation chain](URH_DILATION_FILTER.md) gives a smooth short-divisor projection with vanishing error, exact central prime-square correction, optional three-moment normalization and moving-symbol zero-mode retention. Genuine prime cancellation and universal analytic coverage remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_58](Li_58_SMOOTH_SHORT_DIVISOR_PROJECTION/B-Tier.txt) | SMOOTH_SHORT_DIVISOR_PROJECTION | Li_48, Li_53, Li_54, Li_55 |
| [Li_59](Li_59_FINITE_DILATION_STABLE_SYMBOL/B-Tier.txt) | FINITE_DILATION_STABLE_SYMBOL | Li_58, Li_51, Li_57 |
| [Li_60](Li_60_EXACT_PRIME_SQUARE_CENTRAL_CORRECTION/B-Tier.txt) | EXACT_PRIME_SQUARE_CENTRAL_CORRECTION | Li_59, Li_40 |
| [Li_61](Li_61_CENTRAL_ADAPTED_THREE_MOMENT_MOLLIFIER/B-Tier.txt) | CENTRAL_ADAPTED_THREE_MOMENT_MOLLIFIER | Li_48, Li_59, Li_60 |
| [Li_62](Li_62_DILATION_MODE_RETENTION_FRONTIER/B-Tier.txt) | DILATION_MODE_RETENTION_FRONTIER | Li_53, Li_57, Li_59, Li_61 |

## URH Möbius–Hardy Gram strengthening: Li_63–Li_67

[Finite Möbius–Hardy Gram chain](URH_MOBIUS_HARDY_GRAM.md) gives an all-cutoff zero obstruction, sharp ordinary energy-growth limit, explicit finite divisor Gram form and unconditional boundary contraction. It uses a character-specific companion mollifier for the single-character converse. The cofinal subpower arithmetic estimate and universal analytic coverage remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_63](Li_63_HARDY_ALL_CUTOFF_ZERO_OBSTRUCTION/B-Tier.txt) | HARDY_ALL_CUTOFF_ZERO_OBSTRUCTION | Li_59, Li_62 |
| [Li_64](Li_64_EXACT_MOBIUS_HARDY_GROWTH_LIMIT/B-Tier.txt) | EXACT_MOBIUS_HARDY_GROWTH_LIMIT | Li_22, Li_63 |
| [Li_65](Li_65_FINITE_MOBIUS_RESIDUAL_GRAM/B-Tier.txt) | FINITE_MOBIUS_RESIDUAL_GRAM | Li_63, Li_64 |
| [Li_66](Li_66_UNCONDITIONAL_MOBIUS_BOUNDARY_CONTRACTION/B-Tier.txt) | UNCONDITIONAL_MOBIUS_BOUNDARY_CONTRACTION | Li_59, Li_63, Li_64 |
| [Li_67](Li_67_COFINAL_MOBIUS_HARDY_GRAM_FRONTIER/B-Tier.txt) | COFINAL_MOBIUS_HARDY_GRAM_FRONTIER | Li_53, Li_62, Li_63, Li_64, Li_65, Li_66 |

## URH local Möbius Gram strengthening: Li_68–Li_73

[Local finite Möbius Gram](URH_LOCAL_MOBIUS_GRAM.md) gives distributed principal normalization, a growing-order compact spline, nearly linear divisor localization, exact zero-jet obstructions, logarithmic height cutoff and a polylogarithmic diagonal. Genuine off-diagonal cancellation and universal analytic coverage remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_68](Li_68_DISTRIBUTED_MOBIUS_NORMALIZATION/B-Tier.txt) | DISTRIBUTED_MOBIUS_NORMALIZATION | Li_48, Li_64, Li_66 |
| [Li_69](Li_69_GROWING_ORDER_POLE_FAITHFUL_SPLINE/B-Tier.txt) | GROWING_ORDER_POLE_FAITHFUL_SPLINE | Li_53, Li_63 |
| [Li_70](Li_70_NEAR_LINEAR_DIVISOR_LOCALIZATION/B-Tier.txt) | NEAR_LINEAR_DIVISOR_LOCALIZATION | Li_68, Li_69, Li_54, Li_58 |
| [Li_71](Li_71_LOCAL_HARDY_ZERO_JETS/B-Tier.txt) | LOCAL_HARDY_ZERO_JETS | Li_68, Li_69, Li_70, Li_63, Li_64 |
| [Li_72](Li_72_FINITE_LOCAL_GRAM_LOG_HEIGHT/B-Tier.txt) | FINITE_LOCAL_GRAM_LOG_HEIGHT | Li_69, Li_70, Li_71, Li_65 |
| [Li_73](Li_73_LOCAL_MOBIUS_OFFDIAGONAL_FRONTIER/B-Tier.txt) | LOCAL_MOBIUS_OFFDIAGONAL_FRONTIER | Li_68, Li_71, Li_72, Li_67 |

## URH direct Mertens energy: Li_74–Li_78

[Direct Mertens energy chain](URH_DIRECT_MERTENS_ENERGY.md) replaces the divisor-residual Gram by a cumulative Möbius energy, preserving exact all-cutoff zero-jet obstructions. It derives the finite prefix formula, squarefree diagonal, coprime-core and fixed-modulus variance identities, and unconditional conductor average. The cofinal fixed-character subpower bound and universal coverage remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_74](Li_74_UNNORMALIZED_RECIPROCAL_HARDY_RECEIVER/B-Tier.txt) | UNNORMALIZED_RECIPROCAL_HARDY_RECEIVER | Li_63, Li_64, Li_71 |
| [Li_75](Li_75_DIRECT_MERTENS_ENERGY_GROWTH_LIMIT/B-Tier.txt) | DIRECT_MERTENS_ENERGY_GROWTH_LIMIT | Li_74, Li_64, Li_67 |
| [Li_76](Li_76_PREFIX_GRAM_COPRIME_CORE_REDUCTION/B-Tier.txt) | PREFIX_GRAM_COPRIME_CORE_REDUCTION | Li_75, Li_73 |
| [Li_77](Li_77_FIXED_MODULUS_MERTENS_VARIANCE/B-Tier.txt) | FIXED_MODULUS_MERTENS_VARIANCE | Li_75, Li_76, Li_36 |
| [Li_78](Li_78_DIRECT_MERTENS_COFINAL_FRONTIER/B-Tier.txt) | DIRECT_MERTENS_COFINAL_FRONTIER | Li_75, Li_76, Li_77, Li_45 |

## Montgomery maximal PNT (ordinary zeta): Li_79–Li_83

[Selected exact-extrema conjecture and analytical receivers](MONTGOMERY_MAXIMAL_PNT.md) derives the amplitude constant, a conditional density-one upper estimate, weighted phase-recurrence lower receiver, explicit uniform-excursion gap and principal AHVRPNT transport. RH, phase recurrence (or ELI), and the sharp upper envelope remain open. No conjecture proof is asserted.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_79](Li_79_MONTGOMERY_ZERO_MASS_CONSTANT/B-Tier.txt) | MONTGOMERY_ZERO_MASS_CONSTANT | Li_23, Li_27 |
| [Li_80](Li_80_MONTGOMERY_HIGH_ZERO_MEAN_SQUARE/B-Tier.txt) | MONTGOMERY_HIGH_ZERO_MEAN_SQUARE | Li_79 |
| [Li_81](Li_81_MONTGOMERY_WEIGHTED_PHASE_RECEIVER/B-Tier.txt) | MONTGOMERY_WEIGHTED_PHASE_RECEIVER | Li_79, Li_80, Li_24 |
| [Li_82](Li_82_MONTGOMERY_UNIFORM_EXCURSION_FRONTIER/B-Tier.txt) | MONTGOMERY_UNIFORM_EXCURSION_FRONTIER | Li_79, Li_80, Li_81 |
| [Li_83](Li_83_MONTGOMERY_KING_AHVR_RECEIVER/B-Tier.txt) | MONTGOMERY_KING_AHVR_RECEIVER | Li_22, Li_24, Li_27, Li_75, Li_79, Li_80, Li_81, Li_82 |

## Montgomery multiscale moments: Li_84–Li_88

[Multiscale upper-envelope receiver](MONTGOMERY_MULTISCALE_MOMENTS.md) gives one-sided smoothing, a shorter zero cutoff, a higher-moment density gain under RH, and an alternative signed block-moment provider. An absolute near-resonance count obstructs the naive absolute-value approach. RH, signed block cancellation and the lower-extremum provider remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_84](Li_84_MONTGOMERY_ONE_SIDED_SHORT_ZERO_CUTOFF/B-Tier.txt) | MONTGOMERY_ONE_SIDED_SHORT_ZERO_CUTOFF | Li_79, Li_82 |
| [Li_85](Li_85_MONTGOMERY_HIGH_MOMENT_DENSITY_GAIN/B-Tier.txt) | MONTGOMERY_HIGH_MOMENT_DENSITY_GAIN | Li_84, Li_80 |
| [Li_86](Li_86_MONTGOMERY_MULTISCALE_SUPREMUM_RECEIVER/B-Tier.txt) | MONTGOMERY_MULTISCALE_SUPREMUM_RECEIVER | Li_84, Li_85, Li_82 |
| [Li_87](Li_87_MONTGOMERY_SIGNED_TUPLE_CROWDING/B-Tier.txt) | MONTGOMERY_SIGNED_TUPLE_CROWDING | Li_85, Li_86 |
| [Li_88](Li_88_MONTGOMERY_SIGNED_BLOCK_MOMENT_FRONTIER/B-Tier.txt) | MONTGOMERY_SIGNED_BLOCK_MOMENT_FRONTIER | Li_86, Li_87, Li_81, Li_83 |

## Montgomery local prime moments: Li_89–Li_94

[Local prime-wavelet upper receiver](MONTGOMERY_LOCAL_PRIME_MOMENTS.md) gives exact centered prime windows, vanishing prime-power removal, RH-conditional spectral and mean-square bounds, reduced near moment orders and a fixed fourth-moment far criterion. Repeated atomic prime terms are controlled unconditionally. Genuine signed prime moments, RH and the lower-extremum provider remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_89](Li_89_MONTGOMERY_COMPACT_PRIME_WAVELET/B-Tier.txt) | MONTGOMERY_COMPACT_PRIME_WAVELET | Li_79, Li_82, Li_84 |
| [Li_90](Li_90_MONTGOMERY_PRIME_POWER_TELESCOPING_REMOVAL/B-Tier.txt) | MONTGOMERY_PRIME_POWER_TELESCOPING_REMOVAL | Li_89, Li_40, Li_60 |
| [Li_91](Li_91_MONTGOMERY_LOCAL_WAVELET_SPECTRAL_BOUNDS/B-Tier.txt) | MONTGOMERY_LOCAL_WAVELET_SPECTRAL_BOUNDS | Li_89, Li_90, Li_79, Li_80, Li_85 |
| [Li_92](Li_92_MONTGOMERY_REDUCED_ORDER_MOMENT_RECEIVER/B-Tier.txt) | MONTGOMERY_REDUCED_ORDER_MOMENT_RECEIVER | Li_89, Li_90, Li_91, Li_86 |
| [Li_93](Li_93_MONTGOMERY_CENTERED_FOUR_PRIME_CORRELATION/B-Tier.txt) | MONTGOMERY_CENTERED_FOUR_PRIME_CORRELATION | Li_89, Li_92, Li_87 |
| [Li_94](Li_94_MONTGOMERY_LOCAL_PRIME_MOMENT_FRONTIER/B-Tier.txt) | MONTGOMERY_LOCAL_PRIME_MOMENT_FRONTIER | Li_90, Li_91, Li_92, Li_93, Li_81, Li_83, Li_88 |

## Montgomery centered Hardy–Littlewood aggregate: Li_95–Li_99

[Centered four-point error receiver](MONTGOMERY_CENTERED_HL_AGGREGATE.md) removes all repeated indices under RH, controls the weighted singular-series model unconditionally and identifies the exact signed moving correlation error equivalent to FAR. Master supplies fixed-pattern convergence only; the aggregate, NEAR moments, RH and lower-extremum providers remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_95](Li_95_MONTGOMERY_CENTERED_NEWTON_REPEATED_REMOVAL/B-Tier.txt) | MONTGOMERY_CENTERED_NEWTON_REPEATED_REMOVAL | Li_89, Li_90, Li_91, Li_93 |
| [Li_96](Li_96_MONTGOMERY_WEIGHTED_SINGULAR_SERIES_MODEL/B-Tier.txt) | MONTGOMERY_WEIGHTED_SINGULAR_SERIES_MODEL | Li_95, Li_93 |
| [Li_97](Li_97_MONTGOMERY_SIGNED_CENTERED_HL_AGGREGATE/B-Tier.txt) | MONTGOMERY_SIGNED_CENTERED_HL_AGGREGATE | Li_95, Li_96, Li_92 |
| [Li_98](Li_98_MONTGOMERY_HL_ABSOLUTE_ERROR_BUDGET/B-Tier.txt) | MONTGOMERY_HL_ABSOLUTE_ERROR_BUDGET | Li_96, Li_97 |
| [Li_99](Li_99_MONTGOMERY_MASTER_UNIFORMITY_FRONTIER/B-Tier.txt) | MONTGOMERY_MASTER_UNIFORMITY_FRONTIER | Li_97, Li_98, Li_94, Li_83 |

## Montgomery local fourth-moment receiver: Li_100–Li_104

[Local fourth-moment logarithmic-saving chain](MONTGOMERY_LOCAL_FOURTH_MOMENT.md) gives an adaptive terminal cutoff, RH-conditional interpolation and additive variance bounds, a fixed-order local receiver, smooth-weight additive transport and an exact connected fourth-cumulant target. Classical Montgomery–Soundararajan fourth moments would control fixed positive-power frequencies, but the transition region, RH and lower-extremum provider remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_100](Li_100_MONTGOMERY_ADAPTIVE_TERMINAL_CUTOFF/B-Tier.txt) | MONTGOMERY_ADAPTIVE_TERMINAL_CUTOFF | Li_89, Li_90, Li_91, Li_97 |
| [Li_101](Li_101_MONTGOMERY_LOCAL_FOURTH_LOG_RECEIVER/B-Tier.txt) | MONTGOMERY_LOCAL_FOURTH_LOG_RECEIVER | Li_100, Li_82, Li_91, Li_92 |
| [Li_102](Li_102_MONTGOMERY_ADDITIVE_FOURTH_TRANSPORT/B-Tier.txt) | MONTGOMERY_ADDITIVE_FOURTH_TRANSPORT | Li_100, Li_101, Li_89, Li_95 |
| [Li_103](Li_103_MONTGOMERY_CONNECTED_FOURTH_CORRELATION/B-Tier.txt) | MONTGOMERY_CONNECTED_FOURTH_CORRELATION | Li_102, Li_80, Li_91, Li_97 |
| [Li_104](Li_104_MONTGOMERY_TRANSITION_RANGE_FRONTIER/B-Tier.txt) | MONTGOMERY_TRANSITION_RANGE_FRONTIER | Li_101, Li_102, Li_103, Li_99, Li_81 |

## Montgomery local fractional moments: Li_105–Li_109

[Local Fourier reproduction and fractional-moment chain](MONTGOMERY_LOCAL_FRACTIONAL_MOMENTS.md) gives a positive bandlimited terminal receiver, improved local moment and truncated-variance sufficient conditions, an RH-conditional uniform single-exponential local tail theorem, compact Gevrey arithmetic transport, and an artificial-spectrum limitation of counting plus qualitative LI. The actual moment saving, RH and lower-extremum provider remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_105](Li_105_MONTGOMERY_BANDLIMITED_TERMINAL_RECEIVER/B-Tier.txt) | MONTGOMERY_BANDLIMITED_TERMINAL_RECEIVER | Li_79, Li_81, Li_91, Li_100 |
| [Li_106](Li_106_MONTGOMERY_LOCAL_REPRODUCTION_TRUNCATED_VARIANCE/B-Tier.txt) | MONTGOMERY_LOCAL_REPRODUCTION_TRUNCATED_VARIANCE | Li_105, Li_101 |
| [Li_107](Li_107_MONTGOMERY_UNIFORM_LOCAL_EXPONENTIAL_TAIL/B-Tier.txt) | MONTGOMERY_UNIFORM_LOCAL_EXPONENTIAL_TAIL | Li_105, Li_80, Li_85 |
| [Li_108](Li_108_MONTGOMERY_GEVREY_FRACTIONAL_ARITHMETIC_TRANSPORT/B-Tier.txt) | MONTGOMERY_GEVREY_FRACTIONAL_ARITHMETIC_TRANSPORT | Li_106, Li_53, Li_56, Li_90, Li_102 |
| [Li_109](Li_109_MONTGOMERY_QUALITATIVE_LI_LIMITATION/B-Tier.txt) | MONTGOMERY_QUALITATIVE_LI_LIMITATION | Li_105, Li_106, Li_107, Li_108, Li_104 |

## Montgomery strong ELI obstruction: Li_110–Li_115

[Strong ELI abstract spectral obstruction](MONTGOMERY_STRONG_ELI_OBSTRUCTION.md) constructs arbitrarily small phase-aligned perturbations satisfying Lamzouri's stronger separation condition, preserving fixed-order microscopic correlations, but exhibiting divergent normalized extrema despite the correct limiting tail and positive critical-line completion. This is a countermodel to an abstract implication, not a counterexample to Montgomery for actual zeta. All actual arithmetic providers remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_110](Li_110_MONTGOMERY_PHASE_ALIGNED_MICROPERTURBATIONS/B-Tier.txt) | MONTGOMERY_PHASE_ALIGNED_MICROPERTURBATIONS | Li_105, Li_109 |
| [Li_111](Li_111_MONTGOMERY_STRONG_ELI_SMALL_DIVISOR_OBSTRUCTION/B-Tier.txt) | MONTGOMERY_STRONG_ELI_SMALL_DIVISOR_OBSTRUCTION | Li_110 |
| [Li_112](Li_112_MONTGOMERY_MICROSCOPIC_CORRELATION_TRANSPORT/B-Tier.txt) | MONTGOMERY_MICROSCOPIC_CORRELATION_TRANSPORT | Li_110, Li_111 |
| [Li_113](Li_113_MONTGOMERY_STRONG_ELI_EXTREMAL_COUNTERMODEL/B-Tier.txt) | MONTGOMERY_STRONG_ELI_EXTREMAL_COUNTERMODEL | Li_105, Li_106, Li_107, Li_110, Li_111, Li_112 |
| [Li_114](Li_114_MONTGOMERY_LIMITING_TAIL_EXTREMAL_SEPARATION/B-Tier.txt) | MONTGOMERY_LIMITING_TAIL_EXTREMAL_SEPARATION | Li_111, Li_113 |
| [Li_115](Li_115_MONTGOMERY_POSITIVE_COMPLETION_ARITHMETIC_BOUNDARY/B-Tier.txt) | MONTGOMERY_POSITIVE_COMPLETION_ARITHMETIC_BOUNDARY | Li_24, Li_83, Li_111, Li_112, Li_113, Li_114 |

## Montgomery arithmetic rigidity: Li_116–Li_120

[Arithmetic rigidity and stability](MONTGOMERY_ARITHMETIC_RIGIDITY.md) transports the actual-reference Landau–Gonek estimate to the countermodel under RH, establishes exact atomic and monotonicity rigidity, and gives a quantitative normalized negative-variation stability criterion. Both comparison providers and all actual Montgomery obligations remain open.

| Identity | Name | Requires |
| --- | --- | --- |
| [Li_116](Li_116_MONTGOMERY_LANDAU_GONEK_TRANSPORT/B-Tier.txt) | MONTGOMERY_LANDAU_GONEK_TRANSPORT | Li_110, Li_111, Li_113 |
| [Li_117](Li_117_MONTGOMERY_ATOMIC_LAPLACE_RIGIDITY/B-Tier.txt) | MONTGOMERY_ATOMIC_LAPLACE_RIGIDITY | Li_115, Li_116 |
| [Li_118](Li_118_MONTGOMERY_ARITHMETIC_MONOTONICITY_RIGIDITY/B-Tier.txt) | MONTGOMERY_ARITHMETIC_MONOTONICITY_RIGIDITY | Li_105, Li_115, Li_117 |
| [Li_119](Li_119_MONTGOMERY_NEGATIVE_VARIATION_STABILITY/B-Tier.txt) | MONTGOMERY_NEGATIVE_VARIATION_STABILITY | Li_117, Li_118 |
| [Li_120](Li_120_MONTGOMERY_ARITHMETIC_COMPARISON_FRONTIER/B-Tier.txt) | MONTGOMERY_ARITHMETIC_COMPARISON_FRONTIER | Li_110, Li_113, Li_114, Li_116, Li_119 |
