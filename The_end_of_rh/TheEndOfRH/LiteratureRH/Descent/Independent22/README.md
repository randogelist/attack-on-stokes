# Independent descent from selected URH

The common assumption is `UNIVERSAL_RH selectedUniversal`. Each numbered theorem concludes the existing `CX_RHxx` predicate. RH01, RH02 and RH22 take only the common assumption. Each of the other 19 has its own explicit `Gap` argument. A family parameter, when present, fixes the object of the statement.

[The root definition](../../../../UniversalRH/AxiomaticContext.lean) uses the existing data declaration `RHAX00_FAMILY_DATA`, literal Dedekind zeta and the literal Dirichlet sector. No new axiom chooses providers. The identification of an abstract family with a complete arithmetic family remains a separate mathematical obligation.

## Use one branch

Import its numbered `main` directly. This example uses a Brauer order formula and a selected Artin object. It requires neither an RH06 conclusion nor an RH08 regularity argument.

```lean
import TheEndOfRH.LiteratureRH.Descent.Independent22.RH07.main

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open TheEndOfRH.LiteratureRH TheEndOfRH.LiteratureRH.Descent.Independent22

example (hu : UNIVERSAL_RH selectedUniversal)
    (b : BrauerOrderSupply selectedFamilies.finiteHecke selectedFamilies.artin)
    (w : Nonempty selectedFamilies.artin.Object) :
    CX_RH07 selectedFamilies.artin :=
  RH07.main hu (RH07.of_brauer b w)
```

[The target list](native-targets.txt) gives the 22 exact module specifications for the `The_end_of_rh` package. Each entry imports its own `Spine.Bridge`. The common catalogue defines the statements. No numbered entry imports a sibling proof or the combined proof.

## What each branch needs

**Direct** means no extra gap argument. **Exact** means the local gap is equivalent to that endpoint under the common assumption. **Sufficient** means the input provides a route, without a necessity claim. Two additional equivalences use the provider results below. The links in the third column open the local definitions.

| Entry | Family | Role of the input | Additional input |
| --- | --- | --- | --- |
| [RH01](RH01/main.lean) | Riemann zeta | [Direct](RH01/Spine/Bridge.lean) | None. Use the conductor-one specialization. |
| [RH02](RH02/main.lean) | Dirichlet | [Direct](RH02/Spine/Bridge.lean) | None. Use the literal Dirichlet sector. |
| [RH03](RH03/main.lean) | Totally real fields | [Exact](RH03/Spine/Bridge.lean) | A Dedekind continuation for each totally real field. |
| [RH04](RH04/main.lean) | CM fields | [Exact](RH04/Spine/Bridge.lean) | A Dedekind continuation for each CM field. |
| [RH05](RH05/main.lean) | All number fields | [Exact](RH05/Spine/Bridge.lean) | A Dedekind continuation for each number field. |
| [RH06](RH06/main.lean) | Finite Hecke | [Exact](RH06/Spine/Bridge.lean) | One object in the selected finite Hecke family. |
| [RH07](RH07/main.lean) | Artin zero law | [Sufficient](RH07/Spine/Bridge.lean) | One selected Artin object and a marked universal zero at every nonzero signed order in the strip. |
| [RH08](RH08/main.lean) | Artin holomorphy | [Exact via adapter](RH08/Spine/Bridge.lean) | An Artin regularity supply for the specified data, including regularity on the line. |
| [RH09](RH09/main.lean) | Algebraic Weil | [Sufficient](RH09/Spine/Bridge.lean) | A unitary cover of the given completed family. |
| [RH10](RH10/main.lean) | General Hecke | [Exact](RH10/Spine/Bridge.lean) | One object in the selected general Hecke family. |
| [RH11](RH11/main.lean) | Elliptic curves over ℚ | [Sufficient](RH11/Spine/Bridge.lean) | A completion for each curve and a zero transfer by the shift 1/2 for every compatible completion. |
| [RH12](RH12/main.lean) | Symmetric powers | [Sufficient](RH12/Spine/Bridge.lean) | A completed cover for the supplied symmetric powers. |
| [RH13](RH13/main.lean) | Elliptic over totally real and CM fields | [Sufficient](RH13/Spine/Bridge.lean) | A completed cover and weight one for every label. |
| [RH14](RH14/main.lean) | Tensor products and twists | [Sufficient](RH14/Spine/Bridge.lean) | A completed cover. |
| [RH15](RH15/main.lean) | Modular forms | [Sufficient](RH15/Spine/Bridge.lean) | A unitary cover. |
| [RH16](RH16/main.lean) | Rankin–Selberg | [Sufficient](RH16/Spine/Bridge.lean) | A unitary cover. |
| [RH17](RH17/main.lean) | Automorphic | [Sufficient](RH17/Spine/Bridge.lean) | A unitary cover. |
| [RH18](RH18/main.lean) | Grand RH | [Exact](RH18/Spine/Bridge.lean) | One datum in the selected grand family. |
| [RH19](RH19/main.lean) | Motivic | [Sufficient](RH19/Spine/Bridge.lean) | A completed cover of the registered motives. |
| [RH20](RH20/main.lean) | Selberg class | [Sufficient](RH20/Spine/Bridge.lean) | A unitary cover. |
| [RH21](RH21/main.lean) | Weil over finite fields | [Exact via adapter](RH21/Spine/Bridge.lean) | A spectral cover with the specified Frobenius norm identity. |
| [RH22](RH22/main.lean) | Universal | [Direct](RH22/Spine/Bridge.lean) | None. The level-one tag gives an object, and the zero law is the root hypothesis. |

A [completed cover](../Spine/Covers.lean) requires an object and sends each regular zero at $s$ to a marked universal zero at $s-w/2$. URH then forces $\mathrm{Re}(s)=(w+1)/2$. A unitary cover additionally requires every weight to be zero. These conditions apply to the given family with its given regularity predicate.

## Registry and shared inputs

[Dispatch](Spine/Dispatch.lean) defines `one R i hu m h : Statement R i`. The arguments `m : MatchAt R i` and `h : GapAt R i` are specific to index `i`. The five identifications in `Alignment` are needed only to transport selected conclusions into the corresponding [registry](../../main.lean) fields.

| Slot | Required identification |
| --- | --- |
| RH06 | `R.finiteHecke = selectedFamilies.finiteHecke` |
| RH07 | `R.artin = selectedFamilies.artin` |
| RH10 | `R.unitaryHecke = selectedFamilies.hecke` |
| RH18 | `R.grand = selectedFamilies.grand` |
| RH22 | `R.universal = selectedUniversal` |

[The combined theorem](main.lean) takes `Alignment R`, the common assumption and `Gaps R`. The theorem `iff_urh` gives

```lean
AllStatements R ↔ UNIVERSAL_RH selectedUniversal
```

under the alignment and gap arguments. The reverse implication reads the URH component of RH22. It supplies no analytic proof of URH.

[ProviderAdapters](ProviderAdapters.lean) proves `Shared R ↔ Gaps R`. In a joint proof, one all-fields continuation function serves RH03, RH04 and RH05. This reduces 19 local fields to 17 shared inputs. There is no minimality claim. Each restricted proof remains usable on its own.

## Existing provider routes

- The completed families may use different finite Hecke, general Hecke or motivic [product identities](../Spine/ProductBridge.lean). Their weights remain explicit. A represented first symmetric power can supply elliptic completions.
- `ProviderAdapters.of_inputs` turns [Registry22.Inputs](../Registry22.lean) and selected URH into the alignment and shared inputs. The old seed does not enter any numbered proof.
- RH07 includes signed poles as well as zeros. RH08 asks for entire continuation of the irreducible nontrivial cases. `ProviderAdapters.artin_iff` makes its gap exact under selected URH. The zero law alone supplies no pole cancellation.
- [Independent22AHVR](../../../../../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/Independent22AHVR.lean) connects the field, Hecke, Artin and grand arguments to the earlier AHVRPNT work. It tests only residual fields in the appropriate class. RH07 can use arbitrary Dirichlet levels. RH08 needs the realization, factor expansions and signed moment tests.
- For RH21, `Independent22AHVR.marked` obtains a marked zero from a primitive Dirichlet zero. Under selected URH, `rh21_iff` identifies the spectral gap with nonemptiness and the squared Frobenius norm law. The [norm calculation](../ProviderRH21.lean) identifies that law with RH21. This leaves the geometric content of purity in the hypothesis.

## Exact tests using real parts

[Independent22RealPart](../../../../../OZDI_asym/OZDI_asym/ODD_ZETA_IRRATIONALITY_DENSITY/Independent22RealPart.lean) gives an alternative for RH07, RH09, RH11–RH17, RH19 and RH20. A completed zero at $s$ of weight $w$ only needs a marked universal zero with real part $\mathrm{Re}(s)-w/2$. Its imaginary part may differ. The signed Artin condition uses no weight shift. The elliptic condition uses weight one.

Three theorems distinguish construction from equivalence.

1. `RealPart.forget` turns any original pointwise witness into a real-part witness. This step does not use URH.
2. `RealPart.gap_iff` identifies the projected condition with the original statement for each matched index under selected URH. In the converse direction an existing marked primitive zero suffices once the desired line is known.
3. `RealPart.joint` gives the following statement for an aligned registry.

```lean
AllStatements R ↔ UNIVERSAL_RH selectedUniversal ∧ RealPart.Shared R
```

The right side keeps 17 explicit conditions. The equivalence measures their logical strength and leaves their construction open. Using the desired conclusion to obtain a projected witness would be circular in a proof of that conclusion.

## Scope checks

[Checks](Checks.lean) uses deliberately artificial inputs. The first experiment preserves all five selected identifications. It tests each freely supplied family slot against an incorrect zero line, a missing irreducible case or an incorrect norm. The second experiment varies the abstract family data and uses empty sectors and an artificial signed order. These tests concern the interface. They say nothing about emptiness of a selected sector or failure of a classical conjecture.

A successful native work check verifies the stated conditional theorem at its checked revision. It does not construct an argument of `Gap`, identify the represented families with the full literature objects or certify a proof of RH.
