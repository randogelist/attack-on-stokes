import RamanujansPackage.Spine.Axiomatic.Main
import RamanujansPackage.Spine.Literature.DerivedInputs

set_option autoImplicit false
noncomputable section

namespace RamanujansPackage.Literature

/-!
Literature-input extension of the previously verified axiomatic receiver.
The five existing receiver edges remain admitted. The new named derived
inputs supply their provider premises. Actual Rankin--Selberg realization
and the open WX01 transport are still explicit arguments.
-/

open RamanujansPackage.Axiomatic

/-- The sole nonclassical arithmetic provider in this particular chain.
It is intentionally not declared as a literature axiom. -/
abbrev OpenWX01 (F : RSFamily) : Prop :=
  DirichletRSTestTransport F

noncomputable def LIT_safeIntervals (F : RSFamily) :
    ∀ π : F.Representation, SafeInterval (F.datum π) :=
  fun π => Classical.choice (LIT_DERIVED_SAFE_INTERVAL (F.datum π))

/-- Construct the previous spine's bridge packet from the literature-marked
inputs and the explicit open transport. -/
noncomputable def literatureBridgeInputs
    (F : RSFamily) (L : RSClassicalInputs F) (W : OpenWX01 F) :
    BridgeInputs F where
  WX01 := W
  WA01 := fun π I => LIT_DERIVED_WA01_COMPACT_DUALITY (F.datum π) I
  interval := LIT_safeIntervals F
  WA02 := fun π => LIT_DERIVED_WA02_JUMP_ANALYSIS
    (F.datum π) (LIT_safeIntervals F π) (L.LIT_RS_absoluteConvergence π)
  AX02 := L.LIT_AX02_quadratic
  WA03Block := LIT_DERIVED_WA03_BLOCK_RECOVERY F
  WA03Scale := LIT_DERIVED_WA03_SCALE_ENVELOPE

/-- Primary target with the classical duality provider supplied. -/
theorem AHVRPNT_RS_SPECIALISATION_LITERATURE_CONDITIONAL
    (F : RSFamily) (W : OpenWX01 F) :
    AHVRPNT_RS_SPECIALISATION F :=
  AHVRPNT_RS_SPECIALISATION_EDGE_CLOSURE F W
    (fun π I => LIT_DERIVED_WA01_COMPACT_DUALITY (F.datum π) I)

/-- Full conditional receiver: literature inputs, open WX01, and AHVRPNT.
No new target axiom, GRH assumption, or Ramanujan assumption is introduced. -/
theorem RAMANUJAN_1_4_LITERATURE_CONDITIONAL
    (F : RSFamily) (L : RSClassicalInputs F) (W : OpenWX01 F) :
    AHVRPNT → RSLocalL1Bound F ∧ RAMANUJAN_1_4 F :=
  RAMANUJAN_AX_WA_WX_AXIOMATIC_CLOSURE F (literatureBridgeInputs F L W)

end RamanujansPackage.Literature
