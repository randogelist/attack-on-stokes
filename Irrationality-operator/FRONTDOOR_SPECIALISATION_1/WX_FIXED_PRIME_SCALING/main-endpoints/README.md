# WX03 main-endpoints

The canonical assembly module is [Endpoint_uncompiled.lean](Endpoint_uncompiled.lean).

| Public declaration (namespace NumberTheory.FrontdoorSpecialisation1) | Contract |
|---|---|
| wxFixedPrimeScaling_of_kreinRank | Constructs WX_FIXED_PRIME_SCALING P W1 W2 from the actual WX01 and WX02 inputs |
| wxFixedPrimeScaling_rank_lower | Quantitative lower bound on the intersection dimension along the same record's truncation |

The first three numbered supplications provide truncation, rank and limit proofs. The facade introduces no new premise and selects no second sequence. The record's truncation field is the h-index; the corresponding paper degree cutoff is K = 7h. WX02's rank_lower is now a derived theorem rather than a stored rank field; its source obligations remain explicit in WX02.

The parent Main_uncompiled.lean imports this facade. The conditional receiver still accepts the WX03 record explicitly. The former Derived_uncompiled.lean remains a compatibility import.

## Concrete WX01 route

| Public declaration | Contract |
|---|---|
| wxFixedPrimeScaling_of_constructedResidue | WX03 record on WX01.constructed P using h=2*p+n+2 |
| wxFixedPrimeScaling_constructed_rank_loss | h-p <= d |
| wxFixedPrimeScaling_constructed_linear_lower | p+n+2 <= d |
| wxFixedPrimeScaling_constructed_degree_bound | K=7*h <= 14*d |

These declarations pull supplication_04. They preserve the actual WX01 residue rank bound and require no added research assumption beyond the existing WX02 input. The original generic constructor and main-chain choice remain unchanged. The standalone work-check includes both constructors.

## Standalone work-check target

Package: Irrationality-operator

Target: +FRONTDOOR_SPECIALISATION_1.WX_FIXED_PRIME_SCALING.WorkCheck_uncompiled:leanArts

[WorkCheck_uncompiled.lean](../WorkCheck_uncompiled.lean) imports only this facade and exercises the dependent record, all four proof fields, the exact selector and the quantitative readout. The target is registered by the existing recursive WX03 Lake glob. No compiler request has been submitted and no native result is claimed.

See [the folder index](../README.md) for the import graph and [the B-Tier index](../B_TIER_NATIVE_INDEX.md) for the source dependencies.
