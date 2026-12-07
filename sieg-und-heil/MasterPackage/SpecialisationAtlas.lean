import MasterPackage.SectorIdentity

set_option autoImplicit false
noncomputable section

namespace MasterPackage.SpecialisationAtlas

open LanglandsAssembly
open SectorIdentity

/-!
# Internal specialization atlas

The sector-indexed master remains stronger than several famous conjectures.
This module records the intermediate restrictions explicitly, rather than
calling a stronger master sector itself equivalent to a weaker Challenger.
-/

/-- Equal-slope/fixed-shift restriction of the all-affine correlation sector. -/
abbrev SPECIALISATION_FIXED_SHIFT : Prop :=
  ArithmeticSpecialisations.FixedShiftSector

/-- All fixed positive even pair-gap laws. -/
abbrev SPECIALISATION_PRIME_PAIRS : Prop :=
  ArithmeticSpecialisations.PrimePairSector

/-- Weighted twin-pair law at gap two. -/
abbrev SPECIALISATION_TWIN_WEIGHTED : Prop :=
  ArithmeticSpecialisations.TwinPairSector

/-- The all-affine master sector restricts theoremically to fixed shifts. -/
theorem MASTER_AFFINE_TO_SPECIALISATION_FIXED_SHIFT
    (U : UniversalCompletedLFamily)
    (h : AHVRSectorStatement U REGISTERED_AX_INPUTS .affineCorrelation) :
    SPECIALISATION_FIXED_SHIFT :=
  ArithmeticSpecialisations.AFFINE_HARDY_LITTLEWOOD_TO_FIXED_SHIFT h

/-- Fixed shifts restrict to all positive even pair gaps. -/
theorem SPECIALISATION_FIXED_SHIFT_TO_PRIME_PAIRS
    (h : SPECIALISATION_FIXED_SHIFT) :
    SPECIALISATION_PRIME_PAIRS :=
  ArithmeticSpecialisations.FIXED_SHIFT_TO_PRIME_PAIR_SECTOR h

/-- The pair sector restricts to the distinguished twin gap. -/
theorem SPECIALISATION_PRIME_PAIRS_TO_TWIN_WEIGHTED
    (h : SPECIALISATION_PRIME_PAIRS) :
    SPECIALISATION_TWIN_WEIGHTED :=
  ArithmeticSpecialisations.PRIME_PAIR_SECTOR_TO_TWIN_PAIR h

/--
The fixed-shift specialization is literally the Hardy--Littlewood Challenger.
This is an exact specialization equivalence, not an equivalence with the
stronger all-affine sector.
-/
theorem SPECIALISATION_FIXED_SHIFT_IFF_CHALLENGER_HARDY_LITTLEWOOD :
    SPECIALISATION_FIXED_SHIFT ↔ CHALLENGER_HARDY_LITTLEWOOD := by
  rfl

/-- Named specialization chain from all-affine master law to Hardy--Littlewood. -/
theorem MASTER_AFFINE_TO_FIXED_SHIFT_CHALLENGER
    (U : UniversalCompletedLFamily)
    (h : AHVRSectorStatement U REGISTERED_AX_INPUTS .affineCorrelation) :
    CHALLENGER_HARDY_LITTLEWOOD :=
  SPECIALISATION_FIXED_SHIFT_IFF_CHALLENGER_HARDY_LITTLEWOOD.mp
    (MASTER_AFFINE_TO_SPECIALISATION_FIXED_SHIFT U h)

#print axioms MasterPackage.SpecialisationAtlas.MASTER_AFFINE_TO_FIXED_SHIFT_CHALLENGER

end MasterPackage.SpecialisationAtlas
