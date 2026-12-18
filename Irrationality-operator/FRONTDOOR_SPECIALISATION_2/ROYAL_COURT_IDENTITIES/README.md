# ROYAL_COURT_IDENTITIES

**Branch:** main  
**Scope:** additive KINGS theorem extension within FRONTDOOR_SPECIALISATION_2  
**Root:** `KINGS_CARDINAL_SPECTRUM_THEOREM`  
**Status:** B-Tier indexed construction; not native-verified.

The user-approved CS01–CS07 spine extends the KINGS polynomial-fiber result to cardinality detection, perfect jointly algebraically independent parameter families, the exact transcendence-degree spectrum, and precise modified/classical continuum-hypothesis configurations.

The root is intended to be provable in ordinary classical mathematics without assuming CH. A particular continuum value is only a hypothesis for the corresponding specialized consequence. The original KINGS theorem and native evidence are retained unchanged.

## Navigation

- [Frozen mathematical target](TARGET.md)
- [B-Tier construction index](B-Tier.txt)
- [Machine-readable organization](organisation.json)
- [Existing KINGS native work receipt](../KINGS_THEOREM/KX_FULL_FRONTDOOR_TRANSFER/UNCONDITIONAL_WORK_PASS_3fac855b.json)

| Node | Obligation | Dependencies |
| --- | --- | --- |
| [CS01](CS01_KX04_POLYNOMIAL_FIBERS/B-Tier.txt) | Reuse the compiled KX04 polynomial fibers | KINGS / FRONTDOOR |
| [CS02](CS02_UNCOUNTABLE_CARDINALITY_DETECTION/B-Tier.txt) | Exact uncountable cardinality detection | CS01 |
| [CS03](CS03_MULTIBLOCK_POLYNOMIAL_NOWHERE_DENSE/B-Tier.txt) | Multiblock polynomial relations are nowhere dense | CS01 |
| [CS04](CS04_PERFECT_ALGEBRAIC_INDEPENDENCE/B-Tier.txt) | Perfect algebraically independent set construction | CS01, CS03 |
| [CS05](CS05_EXACT_TRANSCENDENCE_SPECTRUM/B-Tier.txt) | Exact transcendence-degree spectrum | CS02, CS04 |
| [CS06](CS06_MODIFIED_CH_EQUIVALENCES/B-Tier.txt) | Restricted MCH and classical CH equivalences | CS02, CS04, CS05 |
| [CS07](CS07_UNIVERSAL_ROOT_ASSEMBLY/B-Tier.txt) | Universal root assembly | CS01, CS02, CS03, CS04, CS05, CS06 |

## Exact KING / GP / HVR carrier transport

See [ROYAL_COURT_KING_GP_HVR_EXACT_CARRIER.md](ROYAL_COURT_KING_GP_HVR_EXACT_CARRIER.md). The Royal Court readout and the FDSP2 deformed Dirichlet coordinate agree exactly after the documented one-index shift. The same coordinates are character-weighted moments of the code-dependent GP measure and principal-column moments of the positive matrix-valued HVR measure. This transports the Royal Court independence conclusion conditionally to a continuum family of distinct GP/HVR measures. It does not establish native verification of CS01–CS07, FDSP2 hypertranscendence, or equality with the separate continuous SOLOBOLO carrier.

## HVR resolvent Taylor-jet interpretation

See [ROYAL_COURT_HVR_RESOLVENT_JET_INDEPENDENCE.md](ROYAL_COURT_HVR_RESOLVENT_JET_INDEPENDENCE.md). The Royal Court coordinates are exactly the principal-column Taylor coefficients of the code-dependent matrix-Herglotz resolvent after the reciprocal-variable normalization. Thus, conditional on the frozen Royal Court theorem, these resolvent jet entries are jointly algebraically independent over the original countable field K. This is not differential-algebraic independence over C(w), and it does not transfer FDSP2 hypertranscendence.

## Exact FDSP₂ finite specialization

See [ROYAL_COURT_FDSP2_FINITE_SPECIALIZATION.md](ROYAL_COURT_FDSP2_FINITE_SPECIALIZATION.md). The Royal Court coordinates are exactly the values of the FDSP₂ analytic transform at t=1 and s=2k+1 (equivalently the Jet label h=2k+1, t=1, m=l=0 evaluated at s=0 on its concrete analytic representative). This is an exact reindexing identity. Royal Court separately supplies special-value algebraic independence; FDSP₂ germ independence alone does not imply independence after numerical specialization. Derivative-enhanced m>0 or l>0 Royal Court coordinates remain a separate extension.

## CS08 derivative-enhanced fibers

See [CS08_FDSP2_DERIVATIVE_ENHANCED_FIBERS_B-TIER.md](CS08_FDSP2_DERIVATIVE_ENHANCED_FIBERS_B-TIER.md) and [CS08_FULL_CARRIER_FUSION_CORRECTION.md](CS08_FULL_CARRIER_FUSION_CORRECTION.md). The enhanced FDSP₂ specialization remains affine in the original FRONTDOOR digits. Finite coefficient-row independence, binary unisolvence, continuity, and finite-product nowhere-density on the full carrier are derived on paper for 0≤σ≤1. This supports a perfect independent family inside the full H(b,σ) carrier using the generic CS04 fusion core. It does not yet prove the stronger arbitrary uncountable analytic-subset version, because ambient nowhere-density need not persist on an arbitrary perfect subset. This is a new extension, not part of the frozen Royal Court root.

## CS08 binary unisolvence for the full parameter interval

See [CS08_BINARY_UNISOLVENCE_ALL_SIGMA.md](CS08_BINARY_UNISOLVENCE_ALL_SIGMA.md). The earlier positive-σ alphabet-growth restriction is unnecessary: every admissible code has at least two choices at every digit. Tail-spanning coefficient columns provide successive bases, and a finite-difference induction proves that their binary subset sums are unisolvent for polynomials of degree at most the number of stages. This closes the σ=0 on-paper obstruction and extends the CS08 nowhere-density argument to 0≤σ≤1. Lean formalization and Royal Court root verification remain pending.

## Explicit CS08 tail-rank separation

See [CS08_TAIL_RANK_EXPLICIT_SEPARATION.md](CS08_TAIL_RANK_EXPLICIT_SEPARATION.md). The coefficient relation is expanded as a Dirichlet series with polynomial-in-shift coefficients. A least-index argument gives an explicit exponentially decaying remainder, forcing each coefficient polynomial to vanish. Falling-factorial independence separates the t-derivative orders, and the existing FDSP2 prime-row theorem separates the remaining character/shift/log-derivative rows. This proves tail spanning and supplies arbitrarily late invertible digit blocks on paper; Lean formalization remains pending.

## CS08 parent dependency evidence audit

See [CS08_FDSP2_PARENT_EVIDENCE_PIN_AUDIT.md](CS08_FDSP2_PARENT_EVIDENCE_PIN_AUDIT.md). CS08's tail-rank proof uses the exact lower-level FDSP2 theorem prime_rows_independent. Later README documentation reports an R4 pass at c82cc4f4, but the pinned main.lean comment and earlier pinned README conflict with that history. Until the request-bound receipt and transitive source closure are reconciled, parent native evidence is UNKNOWN for this integration. This is an evidence issue, not an additional analytic hypothesis.

## CS08 generic relation scheduler

See [CS08_GENERIC_RELATION_SCHEDULER.md](CS08_GENERIC_RELATION_SCHEDULER.md). It specifies the direct full-carrier implementation: enumerate finite polynomials over the countable enhanced index, form their closed nowhere-dense relations on H(b,σ), and feed them to the existing generic cs04_countable_fusion. The resulting Cantor image is a compact perfect set carrying the jointly algebraically independent enhanced family. This avoids the arbitrary-perfect-subcarrier hypothesis of the higher-level CS04 wrapper.

## Reuse of the generic CS04 fusion core

See [CS08_EXISTING_CS04_FUSION_REUSE.md](CS08_EXISTING_CS04_FUSION_REUSE.md) and [CS08_FULL_CARRIER_FUSION_CORRECTION.md](CS08_FULL_CARRIER_FUSION_CORRECTION.md). The lower-level cs04_countable_fusion is generic in the carrier and relation family and can be reused directly on the full compact perfect H(b,σ) carrier. The higher-level cs04_perfectFusion_native wrapper cannot yet be used, because it requires nowhere-density on every arbitrary perfect subcarrier. The enhanced index can be scheduled directly as a countable type; recoding into DirichletLIndex is optional. The frozen cardinal-spectrum root remains unchanged.

## Characterwise FDSP₂ twist correction

See [CS08_CHARACTERWISE_TWIST_AND_FULL_CARRIER_INTERFACE.md](CS08_CHARACTERWISE_TWIST_AND_FULL_CARRIER_INTERFACE.md). Because the enhanced index varies the primitive character, each coordinate must use its own characterTwist χ; it is not one fixed-twist FDSP₂ family. The coefficient-rank donor remains the ordinary-row restriction of prime_rows_independent for one fixed parent twist, which contains all primitive characters as ordinary labels. The same file gives the direct CS08Index and full-carrier generic-fusion interface.

## Characterwise FDSP₂ specialization and full-carrier interface

See [CS08_CHARACTERWISE_TWIST_AND_FULL_CARRIER_INTERFACE.md](CS08_CHARACTERWISE_TWIST_AND_FULL_CARRIER_INTERFACE.md). Each enhanced coordinate uses its own characterTwist χ; the coefficient-rank donor is the ordinary-row restriction of prime_rows_independent for one fixed parent twist. The document specifies the countable enhanced index and the exact full-carrier topology/fusion inputs.

## Generic finite-block avoidance recovery

See [CS08_GENERIC_FINITE_BLOCK_AVOIDANCE_LEMMA.md](CS08_GENERIC_FINITE_BLOCK_AVOIDANCE_LEMMA.md). This supplies the generic finite-support and polynomial-renaming argument needed to turn the CS04 branch-avoidance output into algebraic independence over P×EnhancedIndex. It avoids incorrectly applying the DirichletLIndex-specialized recovery theorem.

## CS08 analytical provider reduction

See [CS08_ANALYTIC_PROVIDER_REDUCTION.md](CS08_ANALYTIC_PROVIDER_REDUCTION.md). It derives the exact mixed-jet digit formula from FDSP2's Mixed.mixed_eval and Weight.weight_iteratedDeriv_hasSum, identifies the ordinary prime-row donor, gives a uniform continuity majorant, and spells out the finite-product binary unisolvence argument. The new [CS08_ORDINARY_ROW_DONOR.lean](CS08_ORDINARY_ROW_DONOR.lean) isolates the restriction of FDSP2 prime_rows_independent to the ordinary rows with shift 2k+3. Both Lean files are prepared source only.

## CS08 native-facing full-carrier source

The opt-in Lean adapter is [CS08_FULL_CARRIER_PERFECT_INDEPENDENCE.lean](CS08_FULL_CARRIER_PERFECT_INDEPENDENCE.lean). It defines the enhanced index, characterwise FDSP₂ readout, finite polynomial relation scheduler, and a conditional theorem applying the existing `cs04_countable_fusion` engine. The final theorem is conditional only on the explicit `CS08FullCarrierNowhereDense` provider plus the FRONTDOOR full-carrier topology facts, which are discharged in the source from existing compactness/perfectness declarations. The generic finite-support argument recovers algebraic independence on the resulting Cantor image.

The source is registered as an opt-in module in `Irrationality-operator/lakefile.toml` under `RoyalCourtIdentities`; no default target was changed. It has not been compiled or submitted to a native worker. The FDSP₂ prime-row dependency pin and historical receipt remain subject to the separate evidence audit.

## CS08 analytical bottleneck closure audit

See [CS08_ANALYTIC_BOTTLENECK_CLOSURE_AUDIT.md](CS08_ANALYTIC_BOTTLENECK_CLOSURE_AUDIT.md). It consolidates the exact mixed-jet formula, uniform continuity majorant, least-index exponential separation, falling-factorial separation, binary unisolvence, finite-product nowhere-density, and generic fusion consequence. For the full-carrier theorem, no additional analytical conjecture is identified; the remaining work is formalization and source-evidence reconciliation. The stronger arbitrary-uncountable-analytic-subset theorem still needs relative nondegeneracy or countable fibers.

## Exact FDSP₂ prime-row donor audit

See [CS08_PRIME_DONOR_REUSE_AUDIT.md](CS08_PRIME_DONOR_REUSE_AUDIT.md). The pinned Family.prime_rows_independent theorem proves independence of all twisted rows on primes. Restricting to its ordinary summand removes dependence on the fixed parent twist and code. For each fixed deformation derivative order q, the CS08 map (χ,k,m) ↦ Ordinary(χ,2k+3,m) is injective, so this is exactly the required prime-row donor after falling-factorial separation. The generic exponential-polynomial uniqueness lemma is now the only new analytic uniqueness formalization.

## Consolidated analytical conditional closure

See [CS08_ANALYTICAL_FINAL_CONDITIONAL_CLOSURE.md](CS08_ANALYTICAL_FINAL_CONDITIONAL_CLOSURE.md). This is the current consolidated on-paper proof route for the full-carrier CS08 endpoint: exact mixed-jet digit formula, tail rank from exponential-polynomial uniqueness and the ordinary FDSP2 prime rows, uniform continuity, binary unisolvence, multiblock nowhere-density, and reuse of the generic CS04 fusion core. The remaining items are Lean formalization and source-evidence reconciliation, not a newly identified analytical conjecture. The arbitrary analytic-subset and differential-algebraic-independence extensions remain separate.

The KINGS donor root has a native work pass at 3fac855b3e2f7ca139fc0705f389ef75644b4432, run 48181576671, worker leaner-e-02, exit 0. No transitive axiom audit or final certification is promoted by this extension. All CS obligations are new formal work. This publication adds only documentation and index files; no Lean library/default target change, compiler assignment, scheduling, or new axioms.

## Formal source batch

See [FORMAL_SPINE.md](FORMAL_SPINE.md) for proof candidates, remaining explicit contracts, and independent work-check targets. All new source is uncompiled.

CS03 reduction: see [FORMAL_SPINE.md](FORMAL_SPINE.md). A new source-level two-provider root is prepared; native evidence is unchanged.
