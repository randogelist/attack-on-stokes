import CollatzMonks.R5.Certificate.Liminf
import CollatzDeltaOne.PrimeTransfer.Main
import CollatzDeltaOne.Monks.RozierLBH.main

/-! Prime-root orbit certificates. There is no analytic PRT input on this path. -/
namespace CollatzMonks.R5.Certificate
open Filter CollatzDeltaOne.PrimeTransfer
set_option autoImplicit false

theorem ordinary_iff_certificates :
    CollatzDensity.OrdinaryCollatz ↔ CofinalCertificates :=
  Component.ordinary_iff.symm.trans cofinal_criterion

theorem certificates_of_liminf (h : liminf misses atTop = 0) : CofinalCertificates :=
  ordinary_iff_certificates.mp (ordinary_of_liminf h)

theorem at_each_precision (h : liminf misses atTop = 0) :
    ∀ k : ℕ, 1 ≤ k → ∃ X Q y T, Agreement.certify k X Q y T = true :=
  Agreement.finite_criterion.mp (Component.ordinary_iff.mpr (ordinary_of_liminf h))

theorem certificates_of_lbh (h : CollatzDeltaOne.Monks.RozierLBH.CX_LIT_LBH) :
    CofinalCertificates :=
  ordinary_iff_certificates.mp (CollatzDeltaOne.Monks.RozierLBH.main h)

theorem of_integer_shells (h : SmallShells) :
    CollatzDensity.OrdinaryCollatz ∧ CofinalCertificates :=
  ⟨ordinary_of_liminf (smallShells_iff.mp h), certificates_of_liminf (smallShells_iff.mp h)⟩

#check liminf_iff
#print SmallShells
#check ordinary_of_liminf
#check at_each_precision
#print axioms liminf_iff
#print axioms smallShells_iff
#print axioms liminf_of_CX_0
#print axioms ordinary_of_liminf
#print axioms ordinary_iff_certificates
#print axioms certificates_of_liminf
#print axioms at_each_precision
#print axioms certificates_of_lbh
#print axioms of_integer_shells
end CollatzMonks.R5.Certificate
