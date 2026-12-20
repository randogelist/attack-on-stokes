# URH · R03 Hecke realization

20 December 2026 · [Active endpoints](URH_ACTIVE_ENDPOINTS.md) · [Original six roots and their literature links](URH_LITERATURE_LINKS.md)

In the active route, [literal_of_galois_grh](https://github.com/randogelist/attack-on-stokes/blob/37539c5331df0662b605bb44a2bba4a51a5bc8fe/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO02Riesz/Spine/Descent.lean#L78-L80) supplies the Dedekind hypothesis of [URH_iff_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L69-L74). After O01, O03 and O06, the remaining work is the pair of Hecke line laws. The split-prime estimate plays no role in this application.

R03 is the Hecke realization task. It acts on the frozen roots **O04**
(general Hecke) and **O05** (finite-order Hecke). The original O03 is
the Grand root and retains its own hypotheses.

## What changes in the URH proof

For a strip family $H$, remove the objects with a Dirichlet product
presentation. The remaining labels keep their original functions.
The exact statement [line_iff_remainder](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L71-L80) is

$$
\mathrm{RH}(H)\quad\Longleftrightarrow\quad\mathrm{RH}(H_{\mathrm{rem}}).
$$

It takes no Grand RH, selected family or arithmetic model hypothesis.
At the level of a frozen sector, [sector_iff_remainder](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Receiver.lean#L21-L24)
also takes the Grand and literal Dedekind line statements. The distinction
matters because a sector admits other sufficient kinds of transfer.

| Result | Scope |
|---|---|
| [concrete_pair](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L20-L22) | Both sector witnesses for all imaginary translates over the rationals and all Dirichlet characters at any positive modulus. The Grand family parameter is arbitrary. |
| [primitive_class_field](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L24-L26) | A second construction of the primitive finite-order sector from the cyclotomic product. |
| [canonical_iff_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Receiver.lean#L26-L40) | For an arbitrary family record, the two remaining line laws are equivalent to the URH conclusion when the literal Dedekind, Grand and motivic inputs are supplied. |
| [URH_iff_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L69-L74) | The same equivalence for the project's selected data. |
| [URH_of_six_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L76-L82) | Applies the six-root receiver with the O01 tower background and O02 prime estimate unchanged. |
| [URH_of_cofinal_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L84-L93) | Applies the direct route without effective Chebotarev. The two degree-one models are requested only on the remaining labels. |

## Native evidence

[E-06 work check](https://github.com/randogelist/test/actions/runs/50601243537/job/156136512653) · [source ab2e52cb7c46](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean)

The build phase finished with exit 0. All **58** declarations matched the print commands in the submitted entry point by name and line. **53** use only `propext`, `Classical.choice` and `Quot.sound`. The **5** specializations to selected data additionally use `RHAX00_FAMILY_DATA`. No `sorryAx` appeared. Explicit hypotheses are separate from axiom dependencies. These counts describe the R03 work check only.

The [initial build](https://github.com/randogelist/test/actions/runs/50600703329/job/156134807722) exposed two issues in the translation proof, corrected in the checked source. Native work checks and final certification are separate.

Across the four packages in the [six-root index](URH_LITERATURE_LINKS.md) and this R03 check, there are **200 distinct fully qualified declarations**. Of these, 160 have only standard axioms and 40 additionally use the selected-family datum. This comparison uses each package's final indexed job, excludes retries and earlier versions, and counts by namespace and declaration name.

<details>
<summary>Declarations and axiom lists</summary>

| Declaration | Axioms | Print |
|---|---|---|
| [rational_grand](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Rational.lean#L24-L27) | Standard | [line 95](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L95) |
| [rational_model_iff](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Rational.lean#L29-L38) | Standard | [line 96](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L96) |
| [primitive_model](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Rational.lean#L40-L43) | Standard | [line 97](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L97) |
| [character_omission](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Rational.lean#L45-L48) | Standard | [line 98](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L98) |
| [character_model](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Rational.lean#L69-L74) | Standard | [line 99](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L99) |
| [rational_sector](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Rational.lean#L76-L78) | Standard | [line 100](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L100) |
| [character_sector](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Rational.lean#L80-L82) | Standard | [line 101](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L101) |
| [rational_fixed_cover](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Rational.lean#L84-L86) | Standard | [line 102](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L102) |
| [translatedCoeff_norm](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Translated.lean#L22-L27) | Standard | [line 103](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L103) |
| [translatedCoeff_power](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Translated.lean#L29-L36) | Standard | [line 104](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L104) |
| [translate_omissions](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Translated.lean#L39-L52) | Standard | [line 105](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L105) |
| [primitive_twist_model](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Translated.lean#L55-L68) | Standard | [line 106](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L106) |
| [translated_degree](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Translated.lean#L76-L79) | Standard | [line 107](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L107) |
| [translated_grand](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Translated.lean#L81-L88) | Standard | [line 108](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L108) |
| [translated_gl1](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Translated.lean#L90-L91) | Standard | [line 109](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L109) |
| [translated_model](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Translated.lean#L93-L96) | Standard | [line 110](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L110) |
| [translated_sector](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Translated.lean#L98-L99) | Standard | [line 111](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L111) |
| [Presented.line](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L21-L26) | Standard | [line 112](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L112) |
| [presented_single](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L28-L31) | Standard | [line 113](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L113) |
| [presented_twist](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L33-L34) | Standard | [line 114](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L114) |
| [presented_of_rational](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L38-L49) | Standard | [line 115](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L115) |
| [presented_of_blocks](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L53-L62) | Standard | [line 116](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L116) |
| [line_iff_remainder](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L71-L80) | Standard | [line 117](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L117) |
| [line_of_presented](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L82-L85) | Standard | [line 118](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L118) |
| [sector_of_presented](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L87-L89) | Standard | [line 119](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L119) |
| [remainder_model_iff](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L91-L100) | Standard | [line 120](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L120) |
| [restrict_model](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L102-L104) | Standard | [line 121](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L121) |
| [sector_of_remainder](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L106-L108) | Standard | [line 122](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L122) |
| [hecke_pair_of_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L110-L113) | Standard | [line 123](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L123) |
| [sector_iff_remainder](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Receiver.lean#L21-L24) | Standard | [line 124](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L124) |
| [canonical_iff_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Receiver.lean#L26-L40) | Standard | [line 125](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L125) |
| [canonical_of_six](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Receiver.lean#L43-L51) | Standard | [line 126](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L126) |
| [canonical_of_cofinal](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Receiver.lean#L55-L68) | Standard | [line 127](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L127) |
| [Scope.bad_mark](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Scope.lean#L24-L26) | Standard | [line 128](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L128) |
| [Scope.bad_not_rh](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Scope.lean#L28-L31) | Standard | [line 129](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L129) |
| [Scope.bad_no_gl1](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Scope.lean#L33-L35) | Standard | [line 130](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L130) |
| [Scope.replace_hecke](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Scope.lean#L37-L41) | Standard | [line 131](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L131) |
| [Scope.replace_finite_hecke](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Scope.lean#L43-L47) | Standard | [line 132](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L132) |
| [twist_zero_iff](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L20-L33) | Standard | [line 133](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L133) |
| [twist_cover_iff_line](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L37-L40) | Standard | [line 134](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L134) |
| [twist_model_hits_line](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L42-L48) | Standard | [line 135](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L135) |
| [weaker_model_of_missed_point](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L52-L63) | Standard | [line 136](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L136) |
| [primitive_misses_point](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L70-L109) | Standard | [line 137](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L137) |
| [single_grand](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L116-L118) | Standard | [line 138](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L138) |
| [strict_for_single](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L121-L125) | Standard | [line 139](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L139) |
| [concrete_pair](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L20-L22) | Standard | [line 140](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L140) |
| [primitive_class_field](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L24-L26) | Standard | [line 141](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L141) |
| [empty_of_presented](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L28-L33) | Standard | [line 142](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L142) |
| [no_twists_remaining](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L35-L36) | Standard | [line 143](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L143) |
| [no_characters_remaining](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L38-L42) | Standard | [line 144](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L144) |
| [paired_five](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L45-L49) | Standard | [line 145](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L145) |
| [off_line_survives](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L51-L54) | Standard | [line 146](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L146) |
| [bad_remainder_nonempty](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L56-L57) | Standard | [line 147](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L147) |
| [O04_of_remainder](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L61-L63) | Standard + RHAX00 | [line 148](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L148) |
| [O05_of_remainder](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L65-L67) | Standard + RHAX00 | [line 149](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L149) |
| [URH_iff_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L69-L74) | Standard + RHAX00 | [line 150](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L150) |
| [URH_of_six_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L76-L82) | Standard + RHAX00 | [line 151](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L151) |
| [URH_of_cofinal_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L84-L93) | Standard + RHAX00 | [line 152](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L152) |

</details>

## The arithmetic test

A function $f$ passes [Presented](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L17-L19) if one fixed list of
Dirichlet characters and real shifts gives the following identity for
every $0<\Re s<1$.

$$
 f(s)=\prod_{j=1}^r L(s+i t_j,\chi_j)
       \prod_{\ell\in S}(1-\alpha_\ell q_\ell^{-s}),\qquad
 q_\ell\in\mathbb N,\quad q_\ell>1,\quad |\alpha_\ell|\le1.
$$

Both products are finite. The test is an equality of values with witnesses
chosen before examining zeros. It requires no zero-location claim.
In the strip, $|\alpha_\ell q_\ell^{-s}|\le q_\ell^{-\Re s}<1$.
A zero therefore comes from one of the translated characters. Removing
the imprimitive Euler factors preserves its status as a strip zero,
and the translation preserves its real part. [Presented.line](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L21-L26)
combines the existing product exclusion and off-line characterization.

The starting Dirichlet result is an imported project dependency.
[literal_primitive](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCompactGRH.lean#L15-L19) invokes
`LFunction_eq_zero_re_of_isPrimitive` for the actual character L-function.
R03 checks how that result propagates through the following identities.
The axiom readout describes the native build and does not constitute
a separate audit of the arithmetic library or a new proof of its inputs.

| Earlier input | Role | Prior check |
|---|---|---|
| [literal_dirichlet_line](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHCanonical.lean#L33-L37) | The project's primitive Dirichlet line law | [CV-02](https://github.com/randogelist/test/actions/runs/50537265077/job/155936932796) |
| [conductor_model](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHecke.lean#L64-L76) | Finite Euler corrections at the conductor | [W02](https://github.com/randogelist/test/actions/runs/50551457973/job/155981348397) |
| [product_not_outside](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXHeckeLog.lean#L230-L237) and [outside_iff_off_line](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHO04Hecke/Spine/Primitive.lean#L53-L68) | Exclude off-line zeros for the fixed product | [W07](https://github.com/randogelist/test/actions/runs/50553066027/job/155986332930) and [O04](https://github.com/randogelist/test/actions/runs/50596950431/job/156123093434) |

## Concrete realizations

The [rational model](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Rational.lean#L16-L19) indexes primitive characters in degree
one over a single field label representing $\mathbb Q$.
[rational_model_iff](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Rational.lean#L29-L38) characterizes this exact model
by the existing rational presentation predicate. For every $q>0$ the
[character model](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Rational.lean#L69-L74) includes all characters modulo $q$.

The [translated model](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Translated.lean#L71-L74) uses pairs of a primitive character
and a real shift. In [translate_omissions](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Translated.lean#L39-L52) each
deleted local coefficient becomes $\alpha q^{-it}$, preserving its norm.
This gives a degree-one match for every actual translated character.
The model's Grand predicate has only these degree-one objects in scope.

The remaining subfamilies are empty for
[all characters at a fixed positive modulus](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L38-L42)
and [all imaginary translates](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L35-L36).
The [modulo-five example](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L45-L49) partitions the four characters
into two rows of two factors each. Every row is removed, even though
the project's single-character Dirichlet model cannot describe this family.

## Why a value match is stronger than pointwise zero coverage

[twist_zero_iff](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L20-L33) gives the exact union of the strip zero sets
of all the translated Dirichlet functions. A single primitive zero $w$ on
the critical line supplies every point $s$ on that line by taking
$t=\Im w-\Im s$. Conversely the project line theorem locates every
such zero on that line. It follows that

$$
 \mathrm{ZeroCover}(H,\text{all twists}) \iff \mathrm{RH}(H).
$$

The formal statement is [twist_cover_iff_line](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L37-L40).
A zero-dependent choice of twist would restate the desired line law.
The product test avoids that circularity by fixing the value identity
before any zero is specified.

The reduced degree-one model requirement is strictly weaker in general.
Take the comparison universe consisting of a [single primitive character](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L111-L114).
It is nonempty in degree one and satisfies [its Grand predicate](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L116-L118).
If this universe modeled all translates, [twist_model_hits_line](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L42-L48)
would force that one function to vanish at every point of the critical line.
The identity theorem applied to its entire completion rules this out
by [primitive_misses_point](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L70-L109). The remaining labels
of the translate family form the empty type, so the reduced model exists.
[strict_for_single](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Sharpness.lean#L121-L125) proves both conclusions for each
primitive character. Strictness for a particular choice of the project's
selected families would require information about those families.

## What is left for O04 and O05

[remainder_model_iff](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L91-L100) gives the provider's exact
remaining task. For each of the two selected families, every label
without a presentation must have a degree-one standard function in
the same universe $U$, up to the allowed finite deletions.
[restrict_model](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L102-L104) accepts any previous full model.
[hecke_pair_of_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L110-L113) uses one degree-one
GRH hypothesis for both restricted models. It does not interpret an
arbitrary product of degree-one functions as one degree-one representation.

For a concrete family, a proof of presentation for every label suffices
by [sector_of_presented](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Products.lean#L87-L89). For the selected families,
the record type alone cannot supply such a proof. Consider one label
with $f(s)=s-1/4$. It is entire and nonzero at $s=1/2$, so it meets the
strip-family data requirements. Its zero at $1/4$ shows that this label
[survives removal](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L56-L57).
Replacing just the [general](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Scope.lean#L37-L41) or
[finite-order](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Scope.lean#L43-L47) component of any abstract
record by this example makes the corresponding canonical conclusion
false. This tests the interface and makes no assertion about an actual
Hecke character or the intended selected labels.

Thus the rational character results settle concrete instances. Both
selected roots retain their remaining arithmetic obligations. Neither
the original six-root route nor the direct route proves URH from
literature conjectures alone.

## Another sufficient input for O05

There is a useful composition on paper with the existing Dedekind
coverage interface. Write $F$ for the selected finite-order family.
Once the literal Dedekind line law is available, a
[FixedCover](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03Cover.lean#L19-L32) for $F_{\rm rem}$ alone suffices.
For each remaining label choose a literal Dedekind function containing
all its strip zeros. Restrict the literal line law along this cover.
The result is $\mathrm{RH}(F_{\rm rem})$, exactly the second conjunct
of [URH_iff_remainders](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/main.lean#L69-L74). With the Grand input one can
also recover the original sector using [sector_iff_remainder](https://github.com/randogelist/attack-on-stokes/blob/ab2e52cb7c46f2ba790215e3837a1fc19749fc9c/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHR03Hecke/Spine/Receiver.lean#L21-L24).

A proposed cover of this kind must supply its field and prove the zero
transfer. For example, an identity $\zeta_E(s)=F_L(s)G_L(s)$ with
$G_L$ holomorphic throughout the strip suffices for that label. Both the
field and the factorization must be supplied for every remaining label.
This composition is a route for future realization work. It is not
counted as a new native declaration.
