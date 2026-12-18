import FDSN_OZDI_TRANSFER.PreLean.Framework.MomentPrimeRecovery
import FDSN_OZDI_PRIME_LIFT.PrimeLift

/-!
# PNT-DAI conditional closure to numerical OZDI

This module formalizes only the downstream conditional composition.

The upstream PNT-DAI theorem is represented by the explicit implication
  CX_PNT -> RelationImpliesMomentAnnihilation D.

No generalized PNT estimate, RH consequence, shifted AHVR theorem, or
relation-sensitive admission is proved or assumed as a global axiom here.
The supplied transfer theorem is an ordinary theorem argument.

The canonical logarithmic von-Mangoldt moment reconstruction is derived
from the existing pointwise term identity and finite Fubini theorem.
The final numerical receiver is the existing
ozdi_of_relation_moment_admission.

The prime-row independence input remains explicit. It is not silently
promoted to an unconditional theorem by this wrapper.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.DAI

open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
open FDSNOZDIPrimeLift

/-- The exact relation-sensitive output required from the PNT-DAI
analytical transfer. This is deliberately separate from generic
prime equidistribution. -/
abbrev PNT_DAI_RELATION_MOMENT_ADMISSION
    (D : PrincipalAHVRMomentData) : Prop :=
  RelationImpliesMomentAnnihilation D

/-- The conditional PNT-DAI bridge: the selected PNT CX package
must imply relation-sensitive annihilation of every finite
P-gradient moment combination on Re(s) > 1. -/
def PNT_DAI_TRANSFER
    (CX_PNT : Prop) (D : PrincipalAHVRMomentData) : Prop :=
  CX_PNT → PNT_DAI_RELATION_MOMENT_ADMISSION D

/-- Generic conditional closure. All analytical strength is visible
in hTransfer; all arithmetic receiver strength is visible in
hRows; reconstruction is supplied separately. -/
theorem ozdi_of_PNT_DAI_transfer
    (CX_PNT : Prop)
    (D : PrincipalAHVRMomentData)
    (hRows : PrimeRowsIndependent)
    (hReconstruction : PGradientMomentReconstruction D)
    (hTransfer : PNT_DAI_TRANSFER CX_PNT D)
    (hCX : CX_PNT) :
    _root_.OZDI.Statement :=
  ozdi_of_relation_moment_admission
    hRows D hReconstruction (hTransfer hCX)

/-- Canonical principal moment reconstruction is derived from the
exact single-row identity, predecessor-index identity, and finite
Fubini. No RH or AHVR zero-counting assumption is used here. -/
theorem canonicalPrincipalMomentReconstruction :
    PGradientMomentReconstruction canonicalPrincipalMomentData := by
  apply pGradientMomentReconstruction_of_finite_interchange
    canonicalPrincipalMomentData
  · exact pointwiseIdentity_of_rowIdentities
      singleRowTermIdentity_derived
      predecessorCoefficientIdentity_derived
  · exact finiteMomentFubini_of_summability
      principalMomentSummability_derived

/-- Canonical conditional closure from PNT-DAI to OZDI.

Assumptions are intentionally explicit:
* hCX: the selected generalized PNT input package;
* hTransfer: the PNT-DAI relation-sensitive moment-admission theorem;
* hRows: the finite prime-row independence receiver.

The coefficient reconstruction is derived internally. -/
theorem ozdi_of_CX_PNT_DAI
    (CX_PNT : Prop)
    (hCX : CX_PNT)
    (hTransfer :
      PNT_DAI_TRANSFER CX_PNT canonicalPrincipalMomentData)
    (hRows : PrimeRowsIndependent) :
    _root_.OZDI.Statement :=
  ozdi_of_PNT_DAI_transfer
    CX_PNT canonicalPrincipalMomentData hRows
    canonicalPrincipalMomentReconstruction hTransfer hCX

/-- Named conditional endpoint, useful as the public theorem contract. -/
def PNT_DAI_OZDI_CONDITIONAL_CLOSURE : Prop :=
  ∀ (CX_PNT : Prop),
    CX_PNT →
    PNT_DAI_TRANSFER CX_PNT canonicalPrincipalMomentData →
    PrimeRowsIndependent →
    _root_.OZDI.Statement

theorem pnt_dai_ozdi_conditional_closure :
    PNT_DAI_OZDI_CONDITIONAL_CLOSURE := by
  intro CX_PNT hCX hTransfer hRows
  exact ozdi_of_CX_PNT_DAI CX_PNT hCX hTransfer hRows

#check PNT_DAI_RELATION_MOMENT_ADMISSION
#check PNT_DAI_TRANSFER
#check ozdi_of_PNT_DAI_transfer
#check canonicalPrincipalMomentReconstruction
#check ozdi_of_CX_PNT_DAI
#check PNT_DAI_OZDI_CONDITIONAL_CLOSURE
#check pnt_dai_ozdi_conditional_closure

#print axioms canonicalPrincipalMomentReconstruction
#print axioms ozdi_of_PNT_DAI_transfer
#print axioms ozdi_of_CX_PNT_DAI
#print axioms pnt_dai_ozdi_conditional_closure

end FDSNOZDITransfer.PreLean.DAI
