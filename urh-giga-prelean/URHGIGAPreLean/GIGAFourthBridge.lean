import RHRed.GIGAGP_E01.CX_GIGA_GP
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Chebotarev.main

/-!
# GIGA to the split-fourth O02 input

This is a pre-lean bridge contract. It proves the formal composition from
an explicit field-interpretation/prime-row transfer package. It does NOT
construct that package from CX_GIGA_GP.

The target is the exact existing FourthAt predicate on the field's
Dedekind split-prime row, not a generic prime-count surrogate.
-/

set_option autoImplicit false
noncomputable section

namespace URHGIGAPreLean

open Secondgen.Admission.OddURH.SplitPNT

/-- Arithmetic interpretation of GIGA data along one fixed cofinal Galois
tower. admissible marks the levels where the same GIGA data encode the
field row. primeRowTransfer is the substantive estimate still to be
derived; it is deliberately not hidden in the receiver. -/
structure GIGAFieldEncoding
    (Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ)
    (T : Tower) where
  admissible : ℕ → Prop
  cofinal : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ 3 ≤ j ∧ admissible j
  QAt : ℕ → GPArithmetic.Parameters
  dataAt : (j : ℕ) → GPArithmetic.Data (QAt j)
  /-- The actual CM/cyclotomic field carried by GIGA data must be related
  to the O02 tower stage. This is not implied by matching the index j. -/
  stageFieldEmbedding : ∀ j : ℕ, admissible j →
    Nonempty ((dataAt j).E →ₐ[ℚ] (T.stage j).K)
  /-- The genuine prime-row comparison. It must use the displayed field
  embedding and the exact GIGA prime table to control the Dedekind
  `fieldWeight` Riesz sum. -/
  primeRowTransfer :
    ∀ j : ℕ, (hj : admissible j) →
      (dataAt j).E →ₐ[ℚ] (T.stage j).K →
      GPArithmetic.NativeGIGACertificate (dataAt j)
        (Wstar (QAt j) (dataAt j)) →
      FourthAt (T.stage j).K (exponent j)

/-- CX supplies the prescribed-scalar native certificate at every indexed
data instance. The field encoding turns it into the required fourth-power
Riesz bound on cofinally many tower levels. -/
theorem splitFourth_of_CX_and_encoding
    {Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ}
    {T : Tower}
    (hCX : GPArithmetic.CX_GIGA_GP Wstar)
    (E : GIGAFieldEncoding Wstar T) :
    CX_PNT_SPLIT_FOURTH T := by
  intro J
  obtain ⟨j, hJ, hj, hadm⟩ := E.cofinal J
  exact ⟨j, hJ, hj,
    E.primeRowTransfer j hadm
      (Classical.choice (E.stageFieldEmbedding j hadm))
      (GPArithmetic.cx_giga_gp_nativeCertificate hCX (E.QAt j) (E.dataAt j))⟩

/-- Existing O02 receiver, with its exact remaining arithmetic bridge
visible. TowerBackground and all-field Dedekind continuations remain
separate classical suppliers. -/
theorem galoisDedekind_of_CX_and_encoding
    {Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ}
    {T : Tower}
    (hCX : GPArithmetic.CX_GIGA_GP Wstar)
    (E : GIGAFieldEncoding Wstar T)
    (background : TowerBackground T)
    (continuations : Secondgen.Admission.OddURH.O02.GaloisContinuations) :
    TheEndOfRH.GALOIS_DEDEKIND_RH :=
  Secondgen.Admission.OddURH.O02.galois_grh_of_O02
    background continuations (splitFourth_of_CX_and_encoding hCX E)

end URHGIGAPreLean

end