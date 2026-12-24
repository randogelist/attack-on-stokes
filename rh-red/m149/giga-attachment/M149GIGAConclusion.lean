import M149GIGAArithmetic
import M149GIGAEnvelope
import Conclusion

/-! This optional module uses the already supplied M149 nonhalting proof.
It is not a new independent proof of Dirichlet GRH. -/
set_option autoImplicit false

namespace M149GIGAAttachment
open GPArithmetic

theorem blank_iff_prescribed_CX_of_bridge
    (W : (Q : Parameters) → Data Q → ℂ)
    (h : GPArithmetic.M149.AllGIGA ↔ CX_GIGA_GP W) :
    (¬ _root_.M149.Halts _root_.M149.blank) ↔ CX_GIGA_GP W :=
  blank_iff_allGIGA.trans h

-- Both sides have independently supplied proofs in the imported project.
-- Thus this is a genuine logical iff, not a new counterexample-search reduction.
theorem blank_iff_envelope_CX :
    (¬ _root_.M149.Halts _root_.M149.blank) ↔
      CX_GIGA_GP GPArithmetic.M149Envelope.envelopeW :=
  ⟨fun _ => GPArithmetic.M149Envelope.envelope_CX,
    fun _ => _root_.M149.nonhalting⟩

theorem blank_iff_prescribed_CX_of_identity
    (W : (Q : Parameters) → Data Q → ℂ)
    (hW : ∀ Q D, W Q D = GPArithmetic.M149Envelope.envelopeW Q D) :
    (¬ _root_.M149.Halts _root_.M149.blank) ↔ CX_GIGA_GP W :=
  ⟨fun _ => GPArithmetic.M149Envelope.prescribed_CX_of_identity W hW,
    fun _ => _root_.M149.nonhalting⟩

-- The original A0/Zplus can be attached without equality to our choice,
-- once their own paired-envelope bounds have actually been established.
theorem blank_iff_prescribed_factors
    (A Z : (Q : Parameters) → Data Q → ℂ)
    (h : GPArithmetic.M149Envelope.PrescribedFactorBounds A Z) :
    (¬ _root_.M149.Halts _root_.M149.blank) ↔
      CX_GIGA_GP (fun Q D => A Q D * Z Q D) :=
  ⟨fun _ => GPArithmetic.M149Envelope.prescribed_CX_of_factor_bounds A Z h,
    fun _ => _root_.M149.nonhalting⟩

-- In the current imported environment, the full iff for an arbitrary
-- prescribed W is precisely as strong as admission of W itself.
theorem equivalence_iff_admission
    (W : (Q : Parameters) → Data Q → ℂ) :
    (((¬ _root_.M149.Halts _root_.M149.blank) ↔ CX_GIGA_GP W)) ↔
      CX_GIGA_GP W :=
  ⟨fun h => h.mp _root_.M149.nonhalting,
    fun h => ⟨fun _ => h, fun _ => _root_.M149.nonhalting⟩⟩

#print axioms M149GIGAAttachment.blank_iff_prescribed_CX_of_bridge
#print axioms M149GIGAAttachment.blank_iff_envelope_CX
#print axioms M149GIGAAttachment.blank_iff_prescribed_CX_of_identity
#print axioms M149GIGAAttachment.blank_iff_prescribed_factors
#print axioms M149GIGAAttachment.equivalence_iff_admission
end M149GIGAAttachment
