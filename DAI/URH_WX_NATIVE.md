# Selected URH · Native Lean checks

Workers 1, 2 and 3 built these conditional implications with Lean 4.33.0.
Worker 2 handled the extension and block checks. Worker 3 built the selected realization.
Each linked job records build exit 0 on attempt 1 for the source in its row.
The [seven supplier contracts](https://github.com/randogelist/attack-on-stokes/blob/bf20d3bd23e6476d840157f977d1dd646b12eaff/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L4932) remain open.

[Passes by obligation](https://github.com/randogelist/attack-on-stokes/blob/bf20d3bd23e6476d840157f977d1dd646b12eaff/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L9090) maps each checked implication to its missing selected inputs.
The [joint applications](https://github.com/randogelist/attack-on-stokes/blob/bf20d3bd23e6476d840157f977d1dd646b12eaff/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L9242) and [arithmetic tests](https://github.com/randogelist/attack-on-stokes/blob/bf20d3bd23e6476d840157f977d1dd646b12eaff/DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt#L9385) give the exact hypotheses.
[URH_WX_LEAN_PASS_INDEX.json](URH_WX_LEAN_PASS_INDEX.json) indexes the 15 Worker 1 WX jobs through `d6e885347e`, the two successful Worker 2 jobs at `32785d4522` and `9f8d633527`, the Worker 3 realization at `ee044b53d7`, and four earlier URH jobs. The 22 jobs contain 820 reports for 606 distinct qualified names. The extension row counts its 79 final-job reports. The separate 588-query audit below spans eight submissions. It links each printed name to its source command and distinguishes declarations reached through imports.

The package is `OZDI_asym`. Substitute the module name below for `MODULE` in
`+OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.MODULE:leanArts`.
The last two columns count `#print axioms` reports in the build phase.
A joint check can print the same declaration again after importing it.
Counts include these repetitions and exclude cached modules with no output.
“Standard” means `propext`, `Classical.choice` and `Quot.sound`.
“With family data” includes those three and `RHAX00_FAMILY_DATA`.
The request and job links require access to the private scheduler.

| Module | Source | Worker 1 evidence | Standard | With family data |
|---|---|---|---:|---:|
| `URHWXImage` | [`bc5a6f069a`](https://github.com/randogelist/attack-on-stokes/commit/bc5a6f069a50cacc132116c026668726af78008c) | [Request](https://github.com/randogelist/test/blob/2efaf8a4c39c54569516f91e4de2b04c3d71e781/requests/dai-anchors-wximage-bc5a6f069a-e01.json) · [Job 155971026925](https://github.com/randogelist/test/actions/runs/50548149513/job/155971026925) | 49 | 6 |
| `URHWXHeckeScope` | [`02631ab4e3`](https://github.com/randogelist/attack-on-stokes/commit/02631ab4e3ab5d0080fbb299b4105eded507e218) | [Request](https://github.com/randogelist/test/blob/ee50288f5437ae1b6b41a9b048d94df8ff3e7fef/requests/dai-anchors-wxheckescope-02631ab4e3-e01.json) · [Job 155981348397](https://github.com/randogelist/test/actions/runs/50551457973/job/155981348397) | 9 | 5 |
| `URHWX06Check` | [`ebd1aeb698`](https://github.com/randogelist/attack-on-stokes/commit/ebd1aeb6989aa3caf5705fa77cee1a7af20530ef) | [Request](https://github.com/randogelist/test/blob/d19d7873ff914b39cf404cc8dde89bb91a973d50/requests/dai-anchors-wx06check-ebd1aeb698-e01.json) · [Job 155982267640](https://github.com/randogelist/test/actions/runs/50551756400/job/155982267640) | 23 | 11 |
| `URHWX06Check` | [`94d15bd5d9`](https://github.com/randogelist/attack-on-stokes/commit/94d15bd5d9272021d3f0f04fb0c37d22bd916ed3) | [Request](https://github.com/randogelist/test/blob/ff51eb2a0fe4011cc37694c7a75e3094397f45f6/requests/dai-anchors-wx06check-94d15bd5d9-e01.json) · [Job 155983367291](https://github.com/randogelist/test/actions/runs/50552109644/job/155983367291) | 23 | 11 |
| `URHWXHeckeScope` | [`9611fa3588`](https://github.com/randogelist/attack-on-stokes/commit/9611fa3588d8876d808869d2a9caf09b18e77803) | [Request](https://github.com/randogelist/test/blob/f43d4cb1a7747588d4152297166256b8644c5d2a/requests/dai-anchors-wxheckescope-9611fa3588-e01.json) · [Job 155985220723](https://github.com/randogelist/test/actions/runs/50552703670/job/155985220723) | 9 | 5 |
| `URHWX03Check` | [`94bebf100d`](https://github.com/randogelist/attack-on-stokes/commit/94bebf100db9d2258f034433e7055862cbbbb5d0) | [Request](https://github.com/randogelist/test/blob/f3f03348527f15a0bf0a5a362bfd4e897aae9532/requests/dai-anchors-wx03check-94bebf100d-e01.json) · [Job 155986055576](https://github.com/randogelist/test/actions/runs/50552969899/job/155986055576) | 21 | 6 |
| `URHWXHeckeLog` | [`0c3db3382b`](https://github.com/randogelist/attack-on-stokes/commit/0c3db3382b411858fd8fd58506ba946e9115120c) | [Request](https://github.com/randogelist/test/blob/54055dceb703f8aafa0bacb83f62e888d68c9376/requests/dai-anchors-wxheckelog-0c3db3382b-e01.json) · [Job 155986332930](https://github.com/randogelist/test/actions/runs/50553066027/job/155986332930) | 19 | 5 |
| `URHWXGrand` | [`fc9bee4781`](https://github.com/randogelist/attack-on-stokes/commit/fc9bee4781b744f9e11ff68ee235b296fe77b706) | [Request](https://github.com/randogelist/test/blob/8d791493503a9491d5c11421a5c46a69bd158457/requests/dai-anchors-wxgrand-fc9bee4781-e01.json) · [Job 155987950872](https://github.com/randogelist/test/actions/runs/50553581567/job/155987950872) | 9 | 7 |
| `URHWXDedekindScope` | [`a5a48afa37`](https://github.com/randogelist/attack-on-stokes/commit/a5a48afa3730766705b2fa3999aecc829f8ded6a) | [Request](https://github.com/randogelist/test/blob/b9d7900c296c199a2983a69c8d730da7ca7bcc66/requests/dai-anchors-wxdedekindscope-a5a48afa37-e01.json) · [Job 155989718909](https://github.com/randogelist/test/actions/runs/50554145257/job/155989718909) | 7 | 0 |
| `URHWXCheck` | [`ea608b24f7`](https://github.com/randogelist/attack-on-stokes/commit/ea608b24f7f295b7d35d9df117e6f6d24b82af10) | [Request](https://github.com/randogelist/test/blob/85d582f2bd011d9b0d13e26cba6af2302ef860d3/requests/dai-anchors-wxcheck-ea608b24f7-e01.json) · [Job 155991068104](https://github.com/randogelist/test/actions/runs/50554578784/job/155991068104) | 53 | 28 |
| `URHWXCheck` | [`a776f38708`](https://github.com/randogelist/attack-on-stokes/commit/a776f38708fcbc7af2b242e2c8ff6b0be746b481) | [Request](https://github.com/randogelist/test/blob/cb473317914306c40d201179d783b1e1cea97530/requests/dai-anchors-wxcheck-a776f38708-e01.json) · [Job 155997603299](https://github.com/randogelist/test/actions/runs/50556673431/job/155997603299) | 6 | 12 |
| `URHWXGrandEstimates` | [`b488944bc3`](https://github.com/randogelist/attack-on-stokes/commit/b488944bc3ced61f180c2c0287f80e287c5813ac) | [Request](https://github.com/randogelist/test/blob/5ebbb43ac8a09df3e35064bb97092469505f04fb/requests/dai-anchors-wxgrandestimates-b488944bc3-e01.json) · [Job 156003396182](https://github.com/randogelist/test/actions/runs/50558490022/job/156003396182) | 14 | 4 |
| `URHWXPreleanCheck` | [`46b0812e33`](https://github.com/randogelist/attack-on-stokes/commit/46b0812e33fff5675babe7517092fe90aee802da) | [Request](https://github.com/randogelist/test/blob/bf18273614e8a2c5bd7c3c8c28347c382fa4334d/requests/dai-anchors-wxprelean-46b0812e33-e01.json) · [Job 156014584542](https://github.com/randogelist/test/actions/runs/50562018634/job/156014584542) | 53 | 21 |
| `URHWXPreleanCheck` | [`5a48577965`](https://github.com/randogelist/attack-on-stokes/commit/5a4857796513b4f7b2fbec31eacd380cbb06f55a) | [Request](https://github.com/randogelist/test/blob/4a7a6cef9363f543246d4883fa507d8c28417fa7/requests/dai-anchors-wxprelean-5a48577965-e01.json) · [Job 156015850353](https://github.com/randogelist/test/actions/runs/50562421683/job/156015850353) | 31 | 14 |
| `URHConditionalClosure.main` | [`d6e885347e`](https://github.com/randogelist/attack-on-stokes/commit/d6e885347e054d28593185e7b66f6c513aeab6d0) | [Request](https://github.com/randogelist/test/blob/9fe6b9055bd7eb909feb82da638afca74a2ebee7/requests/dai-urh-joint-d6e885347e-e01.json) · [Job 156020943192](https://github.com/randogelist/test/actions/runs/50564042514/job/156020943192) | 8 | 4 |
| `URHWXExtensionCheck` | [`32785d4522`](https://github.com/randogelist/attack-on-stokes/commit/32785d45222a2a0a7cebfc407810febda4772cca) | [Request](https://github.com/randogelist/test/blob/712d56043684c9e8a2cd08a121ef845327085222/requests/dai-anchors-wxext-32785d4522-e02.json) · [Job 156038601804](https://github.com/randogelist/test/actions/runs/50569700233/job/156038601804) | 61 | 18 |
| `URHWX03BlockCheck` | [`9f8d633527`](https://github.com/randogelist/attack-on-stokes/commit/9f8d6335279c890992a15e07ac3a8ac3309b699d) | [Request](https://github.com/randogelist/test/blob/c63980f01986101882926af818f2ddf4d1975e3b/requests/dai-anchors-wxext-9f8d633527-e02.json) · [Job 156041879694](https://github.com/randogelist/test/actions/runs/50570726317/job/156041879694) | 53 | 16 |
| `URHSelectedRealization.main` | [`ee044b53d7`](https://github.com/randogelist/attack-on-stokes/commit/ee044b53d7e19ec994f45a2f93eb4fb0b762c579) | [Request](https://github.com/randogelist/test/blob/40c15396b28f9d7c4d5c1ed501778dc2ae66b46b/requests/dai-urh-selected-realization-ee044b53d7-e03.json) · [Job 156047706666](https://github.com/randogelist/test/actions/runs/50572568457/job/156047706666) | 2 | 15 |

The WX-06 rebuild after removing an unused tactic reproduced all 34 reports.
The WX-01 rebuild after simplifying local instances reproduced all 14 reports.

## Joint grids and arithmetic tests

The [joint closure guide](URH_JOINT_CLOSURE.md) records the [three applications](https://github.com/randogelist/attack-on-stokes/blob/d6e885347e054d28593185e7b66f6c513aeab6d0/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHConditionalClosure/main.lean#L53) in the fifteenth job. All three concluded URH under their explicit hypotheses. The arithmetic equivalence and seven other arithmetic reports use the three standard axioms. The Grand image constructor and three applications additionally use `RHAX00_FAMILY_DATA`. The job did not verify the subsequent paper converses.

## Joint application in §41.4

[URHWXCheck](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXCheck.lean) checks
`selected_urh_shared_grand_image`. The inputs include a Grand adapter,
the selected Hecke lifts, Euler and mixed-product realizations, motivic
reflection, a Grand image with its bounds, and a detection implication.
Detection sends each right-hand motivic mark to a literal Dedekind zero
at the same point. The proof passes that zero through the two covers
and uses the Grand image for both sectors. The signed-order argument
that would supply detection is separate.

The first joint run at `ea608b24f7` also checked the finite coefficient
tests in WX-01, the strip grids in WX-02 and the revised Grand and twist
proofs. Its report for the joint theorem includes `RHAX00_FAMILY_DATA`.

At `a776f38708`, the target covers 156 URH modules in the import graph,
counting the target itself. Worker 1 reused cached dependencies. The additional application
`selected_urh_shared_of_order_cases` obtains both motivic reflection and
detection from `WX05.OrderCase` for each selected object. The axiom
reports for both joint applications include `RHAX00_FAMILY_DATA`.

The joint check at `a776f38708` and the separate WX-04 estimate check at
`b488944bc3` cover all 163 URH module names present at `3e29263730` after
the proof fixes. Their import graphs contain 156 and 121 URH modules
respectively, with 114 in common. Later extensions are outside these
two checks.

## WX-01 through WX-06 extensions

The [joint target](https://github.com/randogelist/attack-on-stokes/blob/46b0812e33fff5675babe7517092fe90aee802da/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXPreleanCheck.lean)
at `46b0812e33` covers all 225 URH module names present at
[`30d1f76f72`](https://github.com/randogelist/attack-on-stokes/commit/30d1f76f72e6602d1ff52fd195bc37747cfc507a).
That includes the previous 163 and 62 more. Twelve later WX-01 place and
Newton modules and the joint target itself bring the graph to 238.
Worker 1 reused cached dependencies. The other 62 URH modules present
at `46b0812e33` were outside the graph.

The imports check the WX-01 Hecke comparisons, WX-02 circle moments,
WX-03 conductor and label tests, WX-04 root counts, WX-05 compact recovery
and WX-06 finite windows and scalar probes. All ten applications printed
by the joint target include `RHAX00_FAMILY_DATA`. None of the 74 reports
in that build lists `sorryAx`. The hypotheses still include the relevant
arithmetic comparisons, growth assumptions or probe matches.

The five earlier jobs failed during compilation. The logs at
[`805c3feae4`](https://github.com/randogelist/test/actions/runs/50559456334/job/156006512434) and
[`b21a1953d9`](https://github.com/randogelist/test/actions/runs/50560094117/job/156008516615)
include the initial errors and the first repairs. The retries at
[`a895aae5bc`](https://github.com/randogelist/test/actions/runs/50560502456/job/156009805356),
[`6e88823fff`](https://github.com/randogelist/test/actions/runs/50561080792/job/156011623984) and
[`9a0aab8a82`](https://github.com/randogelist/test/actions/runs/50561540083/job/156013098021)
trace the remaining Abel kernel, compactness, reflection and probe fixes.

The rerun at `5a48577965` removed redundant proof steps in
`URHWX06Reciprocals` and `URHWX06ProbeImage`. It covered the same 238
modules, rebuilt four of them and emitted 45 reports without warnings
or errors. The same ten joint applications reported the family axiom.

At [`7c1665748f`](https://github.com/randogelist/attack-on-stokes/commit/7c1665748fec3ab17566b3981146fa82dac144a3)
the 238 checked URH sources were unchanged from `5a48577965`.
The 89 URH modules added after the initial snapshot and outside this
check are reachable from the following six entry points. Counts exclude
the 238 and count shared WX-04 imports once.

| Extension | Entry points outside this run | Additional modules |
| --- | --- | ---: |
| WX-02 class series | `URHWXDedekindClassEndpoints` | 14 |
| WX-03 classification | `URHWX03ClassificationCheck` | 21 |
| WX-04 characters and principal example | `URHWXGrandNewton`, `URHWXGrandPrincipal` | 19 |
| WX-05 growth | `URHWX05GrowthCheck` | 12 |
| WX-06 polar products | `URHWX06PolarCheck` | 23 |

## Worker 2 · WX-02 through WX-06

The [extension check](https://github.com/randogelist/attack-on-stokes/blob/32785d45222a2a0a7cebfc407810febda4772cca/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXExtensionCheck.lean)
at `32785d4522` checked all 119 modules that were outside the earlier
238 at [`86c8e6df70`](https://github.com/randogelist/attack-on-stokes/commit/86c8e6df7009aa9105347be7d1f898d46be6a801).
The two graphs together cover all 357 names in that inventory.
The earlier 238 URH source files were unchanged. The new graph has
338 URH modules including the joint target and 218 shared imports.

| Extension | Entry points | New modules | Axiom queries |
| --- | --- | ---: | ---: |
| WX-02 | `URHWXDedekindClassEndpoints` | 14 | 94 |
| WX-03 | `URHWX03ClassificationCheck` | 21 | 79 |
| WX-04 | `URHWXGrandNewton`, `URHWXGrandPrincipal` | 19 | 63 |
| WX-05 | `URHWX05RightCheck` | 29 | 182 |
| WX-06 | `URHWX06PolarCheck`, `URHWX06PrefixCheck` | 36 | 170 |

The final job reused cached dependencies and rebuilt five modules.
It emitted 79 reports. Across the eight submissions, each of the 588
query locations matched an axiom report from a successfully built module
with unchanged URH source and imports at the passing revision. Of these
reports, 507 list the three standard axioms and 81 also list the family
axiom. None lists `sorryAx`. These counts exclude reports from modules
that failed to compile. Only the final job passed the entire target.

In WX-06, `#print axioms applies` referred to a word in a comment.
The corrected query checks `nonzero_of_frequent_ode` where that private
lemma is defined. The 133 type queries are separate from the axiom counts.
The selected-family hypotheses remain explicit.

## Worker 2 · WX-03 block products

The [block check](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockCheck.lean)
at `9f8d633527` covers the 14 additional modules for whole Dirichlet
products. Its 69 axiom reports and 18 type queries are separate from
the extension counts. They enter the index as W17 for WX-I03. The [block record](https://github.com/randogelist/attack-on-stokes/blob/9f8d6335279c890992a15e07ac3a8ac3309b699d/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWX03BlockCheck.lean#L79) gives the cover from the selected block model. A literal product retaining every Dedekind value requires the separate supply or stage witnesses.
The [first submission](https://github.com/randogelist/test/actions/runs/50570039724/job/156039691514)
failed on the character orthogonality identity and the example at level
five. The corrected proofs split on equality of residue classes and use
`one_ne_zero` in `Fin 2`. The successful build reported three warnings
about unused section instances in `URHWX03Grouped` and `URHWX03BlockFinite`.
The block model and the selected literal witnesses remain inputs.

At the W17 revision the four import graphs below covered the 375 URH modules present then.
Each graph's URH source files agree with the corresponding passing revision.
The last column counts each file once in the order shown.

| Target | Passing revision | URH files in graph | Additional files |
| --- | --- | ---: | ---: |
| `URHWXPreleanCheck` | `5a48577965` | 238 | 238 |
| `URHWXExtensionCheck` | `32785d4522` | 338 | 120 |
| `URHConditionalClosure.main` | `d6e885347e` | 157 | 3 |
| `URHWX03BlockCheck` | `9f8d633527` | 185 | 14 |

The 120 files in the second row include the 119 inventory modules and
the new joint entry point. The two Worker 2 batches account for 657
axiom queries in total. Of these, 560 use only the standard axioms and
97 also use the family axiom. No report in that count includes `sorryAx`.

## Worker 3 · Selected realization

[W18](https://github.com/randogelist/test/actions/runs/50572568457/job/156047706666) checked [selected_realization](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/main.lean#L21) and 16 declarations in its [spine](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L508). The two standard-only reports are [Polar.mellin](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L199) and [Polar.line](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L222). The 15 other reports include `RHAX00_FAMILY_DATA`. No W18 report lists `sorryAx`.

* [full_shared_poles](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L443) tests every selected Grand datum. It needs no auxiliary automorphic encoding.
* [full_shared_residual](https://github.com/randogelist/attack-on-stokes/blob/ee044b53d7e19ec994f45a2f93eb4fb0b762c579/OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHSelectedRealization/Spine/URHSelectedRealization.lean#L490) uses the continuation package and encoding and tests only the indicated residual data. The main theorem returns both covers, reflection, a Grand image, ideal rows and URH together.
* Both routes still need compatible completions, lifts, polar factorizations, field comparisons, the corresponding one-sided bounds, finite-Hecke coverage and motivic order cases. The new [paper deductions](URH_Selected_Realization.md) are separate from the printed results.

## What the checks establish

* **BX-10 and BX-12.** [The image theorem](../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/URHWXImage.lean#L121) uses the cofinal-radius argument. It assumes the downward providers, reflection, both right-zero transfers, continuation inputs and energy bounds on the images. The separate dyadic alternative is outside this check.
* **[WX-01](URH_WX01_PRELEAN.md).** `WX01.selected_root` supplies the Hecke cover given a Grand adapter and a lift for every selected Hecke object. It still takes the other six inputs. The scope example checks that those six alone do not force the cover for arbitrary family data. The five BX-15 grid modules also check the conditional cover and its joint applications with WX-02. They leave the selected grid comparisons open. The [prior grid run](https://github.com/randogelist/test/actions/runs/50556315678/job/155996468550) failed in the finite subtype and lattice examples. Only the corrected scope proofs count here.
* **[WX-02](URH_WX02_PRELEAN.md).** `WX02.selected_h2` takes an `EulerRealization` of the selected Hecke family. The [first run](https://github.com/randogelist/test/actions/runs/50552945838/job/155985984138) failed in the Euler proof. The [second](https://github.com/randogelist/test/actions/runs/50553411183/job/155987421247) built the Euler proof and the cover, then failed on the residue comparisons. The successful retry reused those imports and printed seven reports from the scope module.
* **[WX-03](URH_WX03_PRELEAN_PREFIX.txt).** The two selected applications use `WX03.mixedProduct`. Each residual object needs either a cyclic or a trace list from the selected family. The finite-group search over possible fields remains on paper.
* **[WX-03, complete Dirichlet levels](URH_WX03_PRELEAN.md#7-a-complete-dirichlet-level-gives-a-literal-product).** The [first combined run](https://github.com/randogelist/test/actions/runs/50555363755/job/155993530404) failed to find the cyclotomic extension instance over ℚ. Transport along the uniqueness of the rational algebra structure resolves that step. `Cyclotomic.supply` gives the factorization. The selected product route still takes `OutsideLevels` and the cover route takes `OtherZeros`. The [next build](https://github.com/randogelist/test/actions/runs/50555926084/job/155995277833) reached the primitive character membership proof. Applying congruence to the listing equivalence fixed it.
* **[WX-04](URH_WX04_PRELEAN.md).** `GrandReadout.selected_h4` needs completion and Euler data, the root windows, limits at the anchors, tail control and `TestMatch`. The reflection argument alone uses the functional equation and the one-sided mark identifications.
* **[WX-04 estimates](URH_WX04_PRELEAN.md#prelean-estimates-from-the-local-euler-identity).** `GrandReadout.selected_h4_of_euler` derives the analytic estimates given the local Euler identity, growth hypothesis and qualitative root clusters. The selected statistic still requires `TestMatch`. The [first run](https://github.com/randogelist/test/actions/runs/50556398256/job/155996718786) caught the reversed Taylor argument order. The [second](https://github.com/randogelist/test/actions/runs/50557018186/job/155998680462) reached the germ proof and exposed the cutoff type and continuity mismatch. The [third](https://github.com/randogelist/test/actions/runs/50557812853/job/156001207370) built the germ and Euler proofs. The cluster proof needed membership in the underlying multiset of root indices.
* **[WX-05 and WX-I05](URH_WX05_PRELEAN_PREFIX.txt).** The [initial check](https://github.com/randogelist/test/actions/runs/50554955648/job/155992272775) failed on summability in `integral_gap`. The corrected proof uses the sum of `offTerm` directly after simplifying the weights. `WX05.selected_motivic_readout` requires `ResidualModels`. The reflection and signed-order applications still need the corresponding grid or order data.
* **[WX-06 and WX-I06](URH_WX06_PRELEAN_PREFIX.txt).** `WX06.selected_root_with_wx06` constructs the sparse bound from a classification and the arithmetic inputs. `WX06.selected_urh_with_grand_image` still takes a Grand image package and the corresponding motivic hypotheses. The moving-cutoff limit in the [paper argument](URH_WX06_PRELEAN.md) was outside the check.

The axiom reports do not list explicit theorem arguments. A successful build
checks the implications with those arguments in place. It gives no unconditional
proof of Universal RH or independent final certification.
