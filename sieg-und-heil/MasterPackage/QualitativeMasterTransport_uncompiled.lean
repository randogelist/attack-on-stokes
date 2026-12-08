import MasterPackage.QualitativeFiniteWitnessMaster_uncompiled
import MasterPackage.AffineProgressionThickening_uncompiled
import MasterPackage.EnumerationFreeMasterDefect_uncompiled

set_option autoImplicit false
noncomputable section

namespace MasterPackage.QualitativeMasterTransport

open LanglandsAssembly SectorIdentity ChallengerDefinitions
open QualitativeFiniteWitnessMaster AffineProgressionThickening
open EnumerationFreeMasterDefect

/-!
SOURCE ONLY — UNCOMPILED.
Join the previous quantitative scalar route to the exact qualitative root.
The qualitative root itself has no dependency on the V32–V34 estimates;
this adapter does, through the previous one-sided quantitative implication.
-/

theorem LOWER_MASTER_DEFECT_TO_QUALITATIVE_FINITE_SMALLNESS
    (U : UniversalCompletedLFamily) (h : LowerMasterSmallness U) :
    QualitativeFiniteSmallness U :=
  (QUALITATIVE_FINITE_MASTER_IFF_FOUR_CHALLENGERS U).mpr
    (LOWER_MASTER_DEFECT_TO_FOUR_CHALLENGERS U h)

theorem EXACT_MASTER_DEFECT_TO_QUALITATIVE_FINITE_SMALLNESS
    (U : UniversalCompletedLFamily) (h : ExactMasterSmallness U) :
    QualitativeFiniteSmallness U :=
  LOWER_MASTER_DEFECT_TO_QUALITATIVE_FINITE_SMALLNESS U
    (EXACT_MASTER_SMALLNESS_TO_LOWER U h)

/-- The finite root also yields all compatible arithmetic progressions. -/
theorem QUALITATIVE_MASTER_TO_DICKSON_IN_PROGRESSIONS
    (U : UniversalCompletedLFamily) (h : QualitativeFiniteSmallness U) :
    DicksonInCompatibleProgressions :=
  DICKSON_IFF_COMPATIBLE_PROGRESSIONS.mp
    (QUALITATIVE_FINITE_SMALLNESS_TO_DICKSON U h)

/-- And all factorial-spaced repeated constellations. -/
theorem QUALITATIVE_MASTER_TO_REPEATED_BLOCKS
    (U : UniversalCompletedLFamily) (h : QualitativeFiniteSmallness U) :
    DicksonRepeatedBlocks :=
  DICKSON_IFF_REPEATED_PRIME_BLOCKS.mp
    (QUALITATIVE_FINITE_SMALLNESS_TO_DICKSON U h)

theorem LOWER_MASTER_DEFECT_TO_REPEATED_BLOCKS
    (U : UniversalCompletedLFamily) (h : LowerMasterSmallness U) :
    DicksonRepeatedBlocks :=
  QUALITATIVE_MASTER_TO_REPEATED_BLOCKS U
    (LOWER_MASTER_DEFECT_TO_QUALITATIVE_FINITE_SMALLNESS U h)

#print axioms LOWER_MASTER_DEFECT_TO_QUALITATIVE_FINITE_SMALLNESS
#print axioms QUALITATIVE_MASTER_TO_DICKSON_IN_PROGRESSIONS
#print axioms QUALITATIVE_MASTER_TO_REPEATED_BLOCKS
#print axioms LOWER_MASTER_DEFECT_TO_REPEATED_BLOCKS

end MasterPackage.QualitativeMasterTransport
