import LanglandsAssembly.ATierHXY
import LanglandsAssembly.DedekindGrandRHFullChain
import LanglandsAssembly.EndpointConnections

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

/-!
# Dedekind--GrandRH chain down to literal RH

The existing four-node chain is

`DEDEKIND_RH`
  `↔ DedekindCayleyZeroLoss`
  `↔ FamilyCayleyZeroLoss`
  `↔ GRAND_RH_PLUS`.

This module separates two extensions of that chain:

* a one-way reduction to literal Mathlib RH, supplied by the existing
  `GrandRHPlusRiemannSpecialization` interface;
* a genuine five-node equivalence chain, which additionally requires an
  explicit reverse Riemann-to-Dedekind lift.

For a singleton Dedekind family containing only the rational field, the reverse
lift is expected to come from exact identification of its completed Dedekind
zeta datum with the Riemann zeta datum.  For a family containing all number
fields, the reverse lift is a substantive extra statement and is not supplied
by ordinary RH alone in this assembly.
-/

/-- Dedekind RH for the selected family implies literal Mathlib RH. -/
structure DedekindRiemannProjection (K : DedekindFamily) : Prop where
  nativeRH_of_dedekindRH :
    DEDEKIND_RH K → _root_.RiemannHypothesis

/-- The missing reverse direction needed for a genuine equivalence. -/
structure RiemannToDedekindLift (K : DedekindFamily) : Prop where
  dedekindRH_of_nativeRH :
    _root_.RiemannHypothesis → DEDEKIND_RH K

/-- An exact Dedekind-RH/literal-RH equivalence for one selected family. -/
structure DedekindRiemannEquivalence (K : DedekindFamily) : Prop where
  iff_nativeRH :
    DEDEKIND_RH K ↔ _root_.RiemannHypothesis

/-- Projection and reverse lift assemble the exact Dedekind/Riemann bridge. -/
def DedekindRiemannEquivalence.ofProjectionAndLift
    {K : DedekindFamily}
    (P : DedekindRiemannProjection K)
    (L : RiemannToDedekindLift K) :
    DedekindRiemannEquivalence K where
  iff_nativeRH :=
    ⟨P.nativeRH_of_dedekindRH, L.dedekindRH_of_nativeRH⟩

/--
The four equivalences followed by a one-way specialization to literal RH.
This is the strongest generic chain supplied by a top-down specialization
without a reverse Riemann-to-Dedekind theorem.
-/
structure DedekindGrandRHRiemannReductionChain
    (A : ATierGrandRHStructural.IdentityPackage)
    (K : DedekindFamily) (F : LanglandsFamily) : Prop
    extends DedekindGrandRHFullEquivalenceChain A K F where
  grandRHPlus_to_nativeRH :
    GRAND_RH_PLUS F → _root_.RiemannHypothesis

namespace DedekindGrandRHRiemannReductionChain

variable {A : ATierGrandRHStructural.IdentityPackage}
  {K : DedekindFamily} {F : LanglandsFamily}

/-- Dedekind RH reaches literal RH through the complete four-node chain. -/
theorem dedekindRH_to_nativeRH
    (C : DedekindGrandRHRiemannReductionChain A K F) :
    DEDEKIND_RH K → _root_.RiemannHypothesis := by
  intro hDedekind
  apply C.grandRHPlus_to_nativeRH
  exact
    (DedekindGrandRHFullEquivalenceChain.dedekindRH_iff_grandRHPlus
      C.toDedekindGrandRHFullEquivalenceChain).mp hDedekind

/-- Expose the adjacent equivalences and the final one-way RH projection. -/
theorem components
    (C : DedekindGrandRHRiemannReductionChain A K F) :
    (DEDEKIND_RH K ↔ DedekindCayleyZeroLoss A K) ∧
    (DedekindCayleyZeroLoss A K ↔ FamilyCayleyZeroLoss A F) ∧
    (FamilyCayleyZeroLoss A F ↔ GRAND_RH_PLUS F) ∧
    (GRAND_RH_PLUS F → _root_.RiemannHypothesis) ∧
    (DEDEKIND_RH K → _root_.RiemannHypothesis) := by
  exact
    ⟨C.dedekindRH_iff_dedekindCayleyZeroLoss,
      C.dedekindCayleyZeroLoss_iff_familyCayleyZeroLoss,
      C.familyCayleyZeroLoss_iff_grandRHPlus,
      C.grandRHPlus_to_nativeRH,
      C.dedekindRH_to_nativeRH⟩

end DedekindGrandRHRiemannReductionChain

/-- A full four-node chain plus a same-family GrandRH-plus-to-RH specialization. -/
theorem DEDEKIND_GRAND_RH_TO_RIEMANN_REDUCTION_CHAIN
    (A : ATierGrandRHStructural.IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (C : DedekindGrandRHFullEquivalenceChain A K F)
    (S : GrandRHPlusRiemannSpecialization F) :
    DedekindGrandRHRiemannReductionChain A K F where
  toDedekindGrandRHFullEquivalenceChain := C
  grandRHPlus_to_nativeRH := S.nativeRH_of_grandRHPlus

/--
The complete five-node equivalence chain

`DEDEKIND_RH`
  `↔ DedekindCayleyZeroLoss`
  `↔ FamilyCayleyZeroLoss`
  `↔ GRAND_RH_PLUS`
  `↔ RiemannHypothesis`.
-/
structure DedekindGrandRHRiemannFullEquivalenceChain
    (A : ATierGrandRHStructural.IdentityPackage)
    (K : DedekindFamily) (F : LanglandsFamily) : Prop
    extends DedekindGrandRHFullEquivalenceChain A K F where
  grandRHPlus_iff_nativeRH :
    GRAND_RH_PLUS F ↔ _root_.RiemannHypothesis

namespace DedekindGrandRHRiemannFullEquivalenceChain

variable {A : ATierGrandRHStructural.IdentityPackage}
  {K : DedekindFamily} {F : LanglandsFamily}

/-- Compose the full chain from Dedekind RH to literal RH. -/
theorem dedekindRH_iff_nativeRH
    (C : DedekindGrandRHRiemannFullEquivalenceChain A K F) :
    DEDEKIND_RH K ↔ _root_.RiemannHypothesis :=
  (DedekindGrandRHFullEquivalenceChain.dedekindRH_iff_grandRHPlus
    C.toDedekindGrandRHFullEquivalenceChain).trans
      C.grandRHPlus_iff_nativeRH

/-- Every fixed H_XY criterion joins the same equivalence chain. -/
theorem grandRHPlus_iff_hxy
    (C : DedekindGrandRHRiemannFullEquivalenceChain A K F)
    (X Y : ℕ) :
    GRAND_RH_PLUS F ↔ ATierHXY.HXY X Y :=
  C.grandRHPlus_iff_nativeRH.trans
    (ATierHXY.HXY_iff_nativeRH X Y).symm

/-- The zero-budget H00 node joins the same equivalence chain. -/
theorem grandRHPlus_iff_h00
    (C : DedekindGrandRHRiemannFullEquivalenceChain A K F) :
    GRAND_RH_PLUS F ↔ ATierHXY.H00 :=
  C.grandRHPlus_iff_nativeRH.trans ATierHXY.H00_iff_nativeRH.symm

/-- Dedekind RH is equivalent to every fixed H_XY criterion. -/
theorem dedekindRH_iff_hxy
    (C : DedekindGrandRHRiemannFullEquivalenceChain A K F)
    (X Y : ℕ) :
    DEDEKIND_RH K ↔ ATierHXY.HXY X Y :=
  C.dedekindRH_iff_nativeRH.trans
    (ATierHXY.HXY_iff_nativeRH X Y).symm

/-- Expose all adjacent links and the principal composites simultaneously. -/
theorem components
    (C : DedekindGrandRHRiemannFullEquivalenceChain A K F) :
    (DEDEKIND_RH K ↔ DedekindCayleyZeroLoss A K) ∧
    (DedekindCayleyZeroLoss A K ↔ FamilyCayleyZeroLoss A F) ∧
    (FamilyCayleyZeroLoss A F ↔ GRAND_RH_PLUS F) ∧
    (GRAND_RH_PLUS F ↔ _root_.RiemannHypothesis) ∧
    (DEDEKIND_RH K ↔ _root_.RiemannHypothesis) := by
  exact
    ⟨C.dedekindRH_iff_dedekindCayleyZeroLoss,
      C.dedekindCayleyZeroLoss_iff_familyCayleyZeroLoss,
      C.familyCayleyZeroLoss_iff_grandRHPlus,
      C.grandRHPlus_iff_nativeRH,
      C.dedekindRH_iff_nativeRH⟩

end DedekindGrandRHRiemannFullEquivalenceChain

/-- A Dedekind/Riemann equivalence extends the complete four-node chain. -/
theorem FULL_DEDEKIND_GRAND_RH_RIEMANN_EQUIVALENCE_CHAIN
    (A : ATierGrandRHStructural.IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (C : DedekindGrandRHFullEquivalenceChain A K F)
    (R : DedekindRiemannEquivalence K) :
    DedekindGrandRHRiemannFullEquivalenceChain A K F where
  toDedekindGrandRHFullEquivalenceChain := C
  grandRHPlus_iff_nativeRH :=
    (DedekindGrandRHFullEquivalenceChain.grandRHPlus_iff_dedekindRH C).trans
      R.iff_nativeRH

/-- Projection plus reverse lift is an equivalent constructor for the full chain. -/
theorem FULL_DEDEKIND_GRAND_RH_RIEMANN_EQUIVALENCE_CHAIN_OF_LIFT
    (A : ATierGrandRHStructural.IdentityPackage)
    {K : DedekindFamily} {F : LanglandsFamily}
    (C : DedekindGrandRHFullEquivalenceChain A K F)
    (P : DedekindRiemannProjection K)
    (L : RiemannToDedekindLift K) :
    DedekindGrandRHRiemannFullEquivalenceChain A K F :=
  FULL_DEDEKIND_GRAND_RH_RIEMANN_EQUIVALENCE_CHAIN A C
    (DedekindRiemannEquivalence.ofProjectionAndLift P L)

end LanglandsAssembly
