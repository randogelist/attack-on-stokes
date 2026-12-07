import MasterPackage.SpecialisationAtlas
import MasterPackage.SpectralSpecialisations

set_option autoImplicit false
noncomputable section

namespace MasterPackage.SpecialisationAtlasV2

open LanglandsAssembly
open SectorIdentity
open SpecialisationAtlas

/-!
# Internal specialization atlas V2

The one-point master sector is the stronger character-wise sharp-lift
condition. Its natural downstream specialization is the literal sharp
reconstruction statement. That specialization is exactly the AHVRPNT
Challenger.

This preserves the distinction:
master one-point sector -> sharp-reconstruction specialization <-> Challenger.
-/

/-- Literal sharp AHVRPNT reconstruction as the natural one-point specialization. -/
abbrev SPECIALISATION_SHARP_AHVRPNT : Prop :=
  AHVRPNTSharpCutoff.AHVRPNT_UNCONDITIONAL

/-- The stronger one-point master sector projects to sharp reconstruction. -/
theorem MASTER_ONE_POINT_TO_SPECIALISATION_SHARP_AHVRPNT
    (U : UniversalCompletedLFamily)
    (h : AHVRSectorStatement U REGISTERED_AX_INPUTS .onePoint) :
    SPECIALISATION_SHARP_AHVRPNT :=
  SpectralSpecialisations.ONE_POINT_TO_SHARP_AHVRPNT h

/-- The sharp-reconstruction specialization is literally the AHVRPNT Challenger. -/
theorem SPECIALISATION_SHARP_AHVRPNT_IFF_CHALLENGER_AHVRPNT :
    SPECIALISATION_SHARP_AHVRPNT ↔ CHALLENGER_AHVRPNT := by
  rfl

#print axioms MasterPackage.SpecialisationAtlasV2.MASTER_ONE_POINT_TO_SPECIALISATION_SHARP_AHVRPNT

end MasterPackage.SpecialisationAtlasV2
