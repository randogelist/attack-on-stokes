import RHRed.GIGAGP_E01.CX_GIGA_GP
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.main
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.main

/-!
# GIGA to O02 through the full Dedekind logarithmic Euler row

This refines the O02 arithmetic target from FourthAt (the completely-split
prime row) to FieldFourth (the full logarithmic Euler row). The existing
Riesz comparison theorem converts FieldFourth back to FourthAt for every
exponent a > 1/2.

The field embedding and field-row transfer remain explicit arithmetic
obligations. An embedding of the GIGA CM/cyclotomic field into a tower stage
does not by itself prove the field-row transfer.
-/

set_option autoImplicit false
noncomputable section

namespace URHGIGAPreLean

open Secondgen.Admission.OddURH.SplitPNT
open Secondgen.Admission.OddURH.O02Riesz

/-- Exact GIGA-to-field interpretation package for one cofinal Galois tower.
The target is the full logarithmic Dedekind row, not only completely split
rational primes. -/
structure GIGAFieldFourthEncoding
    (Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ)
    (T : Tower) where
  admissible : ℕ → Prop
  cofinal : ∀ J : ℕ, ∃ j : ℕ, J ≤ j ∧ 3 ≤ j ∧ admissible j
  QAt : ℕ → GPArithmetic.Parameters
  dataAt : (j : ℕ) → GPArithmetic.Data (QAt j)
  /-- The actual CM/cyclotomic field represented by the GIGA datum embeds
  into the cofinal Galois stage. This is not a prime-row comparison. -/
  stageFieldEmbedding : ∀ j, admissible j →
    Nonempty ((dataAt j).E →ₐ[ℚ] (T.stage j).K)
  /-- The substantive arithmetic transfer: the exact native certificate
  for the prescribed scalar yields the full field-logarithmic Riesz lower
  bound at this same tower stage. -/
  fieldFourthTransfer :
    ∀ j, (hj : admissible j) →
      (dataAt j).E →ₐ[ℚ] (T.stage j).K →
      GPArithmetic.NativeGIGACertificate (dataAt j)
        (Wstar (QAt j) (dataAt j)) →
      FieldFourth (T.stage j).K (exponent j)

/-- Convert the full field-logarithmic lower bound to the frozen O02
completely-split fourth-power input using the existing unconditional
Riesz-discard theorem. -/
theorem splitFourth_of_CX_fieldFourth
    {Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ}
    {T : Tower}
    (hCX : GPArithmetic.CX_GIGA_GP Wstar)
    (E : GIGAFieldFourthEncoding Wstar T) :
    CX_PNT_SPLIT_FOURTH T := by
  intro J
  obtain ⟨j, hJ, hj, hadm⟩ := E.cofinal J
  let i := Classical.choice (E.stageFieldEmbedding j hadm)
  have hN := GPArithmetic.cx_giga_gp_nativeCertificate hCX
    (E.QAt j) (E.dataAt j)
  have hField := E.fieldFourthTransfer j hadm i hN
  have ha := (exponent_range hj).1
  have hFourth : FourthAt (T.stage j).K (exponent j) :=
    fourth_of_fieldFourth (T.stage j).K ha hField
  exact ⟨j, hJ, hj, hFourth⟩

/-- The direct Dedekind RH input to the frozen six-link receiver. -/
theorem galoisDedekind_of_CX_fieldFourth
    {Wstar : (Q : GPArithmetic.Parameters) → GPArithmetic.Data Q → ℂ}
    {T : Tower}
    (hCX : GPArithmetic.CX_GIGA_GP Wstar)
    (E : GIGAFieldFourthEncoding Wstar T)
    (background : TowerBackground T)
    (continuations : Secondgen.Admission.OddURH.O02.GaloisContinuations) :
    TheEndOfRH.GALOIS_DEDEKIND_RH :=
  Secondgen.Admission.OddURH.O02.galois_grh_of_O02
    background continuations (splitFourth_of_CX_fieldFourth hCX E)

end URHGIGAPreLean

end
