import LanglandsAssembly.DedekindGrandRHStrengthening

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural

/-!
# Full Dedekind--GrandRH equivalence chain

This module records the complete four-node chain

`DEDEKIND_RH`
  `↔ DedekindCayleyZeroLoss`
  `↔ FamilyCayleyZeroLoss`
  `↔ GRAND_RH_PLUS`.

The first and third equivalences are supplied by the structural identity
package.  The middle equivalence is exactly the reduced B-Tier Cayley bridge.
No inhabitant of that bridge is manufactured here.
-/

/-- The three adjacent equivalences constituting the full four-node chain. -/
structure DedekindGrandRHFullEquivalenceChain
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily) : Prop where
  dedekindRH_iff_dedekindCayleyZeroLoss :
    DEDEKIND_RH K ↔ DedekindCayleyZeroLoss A K
  dedekindCayleyZeroLoss_iff_familyCayleyZeroLoss :
    DedekindCayleyZeroLoss A K ↔ FamilyCayleyZeroLoss A F
  familyCayleyZeroLoss_iff_grandRHPlus :
    FamilyCayleyZeroLoss A F ↔ GRAND_RH_PLUS F

namespace DedekindGrandRHFullEquivalenceChain

variable {A : IdentityPackage} {K : DedekindFamily}
  {F : LanglandsFamily}

/-- Compose the first two links of the chain. -/
theorem dedekindRH_iff_familyCayleyZeroLoss
    (C : DedekindGrandRHFullEquivalenceChain A K F) :
    DEDEKIND_RH K ↔ FamilyCayleyZeroLoss A F :=
  C.dedekindRH_iff_dedekindCayleyZeroLoss.trans
    C.dedekindCayleyZeroLoss_iff_familyCayleyZeroLoss

/-- Compose the final two links of the chain. -/
theorem dedekindCayleyZeroLoss_iff_grandRHPlus
    (C : DedekindGrandRHFullEquivalenceChain A K F) :
    DedekindCayleyZeroLoss A K ↔ GRAND_RH_PLUS F :=
  C.dedekindCayleyZeroLoss_iff_familyCayleyZeroLoss.trans
    C.familyCayleyZeroLoss_iff_grandRHPlus

/-- Compose all three adjacent links. -/
theorem dedekindRH_iff_grandRHPlus
    (C : DedekindGrandRHFullEquivalenceChain A K F) :
    DEDEKIND_RH K ↔ GRAND_RH_PLUS F :=
  C.dedekindRH_iff_dedekindCayleyZeroLoss.trans
    (C.dedekindCayleyZeroLoss_iff_familyCayleyZeroLoss.trans
      C.familyCayleyZeroLoss_iff_grandRHPlus)

/-- The endpoint equivalence in the orientation used by `GRAND_RH_PLUS`. -/
theorem grandRHPlus_iff_dedekindRH
    (C : DedekindGrandRHFullEquivalenceChain A K F) :
    GRAND_RH_PLUS F ↔ DEDEKIND_RH K :=
  C.dedekindRH_iff_grandRHPlus.symm

/-- Expose the three adjacent links and their total composite simultaneously. -/
theorem components
    (C : DedekindGrandRHFullEquivalenceChain A K F) :
    (DEDEKIND_RH K ↔ DedekindCayleyZeroLoss A K) ∧
    (DedekindCayleyZeroLoss A K ↔ FamilyCayleyZeroLoss A F) ∧
    (FamilyCayleyZeroLoss A F ↔ GRAND_RH_PLUS F) ∧
    (DEDEKIND_RH K ↔ GRAND_RH_PLUS F) := by
  exact ⟨C.dedekindRH_iff_dedekindCayleyZeroLoss,
    C.dedekindCayleyZeroLoss_iff_familyCayleyZeroLoss,
    C.familyCayleyZeroLoss_iff_grandRHPlus,
    C.dedekindRH_iff_grandRHPlus⟩

end DedekindGrandRHFullEquivalenceChain

/-- A reduced Cayley bridge canonically yields the complete four-node chain. -/
theorem FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_CAYLEY_BRIDGE
    (A : IdentityPackage) (K : DedekindFamily)
    (F : LanglandsFamily)
    (B : DedekindGrandRHCayleyBridge A K F) :
    DedekindGrandRHFullEquivalenceChain A K F where
  dedekindRH_iff_dedekindCayleyZeroLoss :=
    DEDEKIND_RH_iff_cayleyZeroLoss A K
  dedekindCayleyZeroLoss_iff_familyCayleyZeroLoss := B.symm
  familyCayleyZeroLoss_iff_grandRHPlus :=
    (GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F).symm

/-- Minimal construction of the full chain from transport and embedding. -/
theorem FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_TRANSPORT_AND_EMBEDDING
    (A : IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (T : DedekindCayleyTransport A K F)
    (E : DedekindSubfamilyEmbedding K F) :
    DedekindGrandRHFullEquivalenceChain A K F :=
  FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_CAYLEY_BRIDGE A K F
    (DEDEKIND_GRAND_RH_CAYLEY_BRIDGE_OF_TRANSPORT_AND_EMBEDDING T E)

/-- The original positive-reduction route now produces the full chain. -/
theorem FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_POSITIVE_REDUCTION
    (A : IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (R : PositiveDedekindCayleyReduction A K F)
    (E : DedekindSubfamilyEmbedding K F) :
    DedekindGrandRHFullEquivalenceChain A K F :=
  FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_TRANSPORT_AND_EMBEDDING
    A R.toCayleyTransport E

/-- A matching-real-part zero cover produces the full chain. -/
theorem FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_REAL_PART_ZERO_COVER
    (A : IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (C : DedekindRealPartZeroCover K F)
    (E : DedekindSubfamilyEmbedding K F) :
    DedekindGrandRHFullEquivalenceChain A K F :=
  FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_TRANSPORT_AND_EMBEDDING
    A (C.toCayleyTransport A) E

/-- A finite positive Dedekind defect decomposition produces the full chain. -/
theorem FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_FINITE_DECOMPOSITION
    (A : IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (R : FinitePositiveDedekindCayleyDecomposition A K F)
    (E : DedekindSubfamilyEmbedding K F) :
    DedekindGrandRHFullEquivalenceChain A K F :=
  FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_TRANSPORT_AND_EMBEDDING
    A R.toCayleyTransport E

/-- The full chain instantiated by the allowed A-Tier identity adapter. -/
theorem A_TIER_FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN
    {K : DedekindFamily} {F : LanglandsFamily}
    (T : DedekindCayleyTransport
      ATierGrandRHStructural.identities K F)
    (E : DedekindSubfamilyEmbedding K F) :
    DedekindGrandRHFullEquivalenceChain
      ATierGrandRHStructural.identities K F :=
  FULL_DEDEKIND_GRAND_RH_EQUIVALENCE_CHAIN_OF_TRANSPORT_AND_EMBEDDING
    ATierGrandRHStructural.identities T E

end LanglandsAssembly
