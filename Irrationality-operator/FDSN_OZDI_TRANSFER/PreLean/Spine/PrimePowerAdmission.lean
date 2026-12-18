import FDSN_OZDI_TRANSFER.PreLean.AX_main

/-!
# Cofinal QQRH -> prime-power arithmetic control -> P-functional -> OZDI

This module splits the former opaque RH/cofinal-QQRH-to-PFA provider into
two mathematically distinct obligations:

(1) the analytic/arithmetic output of the cofinal angular-scale branch:
    every numerical relation has zero prime-indexed P-gradient coefficients;

(2) finite-support prime coefficient separation:
    vanishing of those prime coefficients forces the evaluated polynomial
    gradient to vanish.

The second statement is an algebraic separation lemma and should be proved
independently of RH. Neither obligation is hidden as an axiom here.

The P-functional receiver remains the already passed structural theorem.
-/ 

noncomputable section

namespace FDSNOZDITransfer.PreLean.PrimePowerAdmission

open FDSNOZDITransfer.PreLean
open FDSNOZDITransfer.PreLean.SelectedAX
open CX01OZDI

/-- Arithmetic output required from the cofinal QQRH branch.

The index q-1 corresponds to the coefficient whose Dirichlet integer is
q. The conclusion is deliberately prime-indexed: it is the arithmetic
support on which the leading-log/leading-exponent separation argument acts.
-/
def CofinalQQRHPrimePowerControl : Prop :=
  ∀ (hRH : ClassicalRH),
    CofinalQQRH →
    FiniteArithmeticAX →
    ∀ p : Poly, Relation p →
    ∀ q : ℕ, q.Prime →
      coefficient p (q - 1) = 0

/-- Algebraic separation obligation: a finite Dirichlet-gradient
coefficient family cannot vanish at every prime unless the evaluated
gradient vanishes. This is independent of RH and QQRH. -/
def PrimeCoefficientSeparation : Prop :=
  ∀ p : Poly, Relation p →
    (∀ q : ℕ, q.Prime → coefficient p (q - 1) = 0) →
    ∀ i : Index, gradient p i = 0

/-- The two arithmetic obligations rule out a nonzero minimal relation. -/
theorem ozdi_of_prime_power_admission
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (hPrimeControl : CofinalQQRHPrimePowerControl)
    (hPrimeSeparation : PrimeCoefficientSeparation) :
    _root_.OZDI.Statement := by
  by_contra hOZDI
  obtain ⟨p, hp, hrel, hgrad⟩ := minimalRelationBridge_derived hOZDI
  have hprimeZero :
      ∀ q : ℕ, q.Prime → coefficient p (q - 1) = 0 :=
    hPrimeControl hRH hCofinal finiteArithmeticAX_available p hrel
  have hgradientZero : ∀ i : Index, gradient p i = 0 :=
    hPrimeSeparation p hrel hprimeZero
  obtain ⟨i, hi⟩ := hgrad
  exact hi (hgradientZero i)

/-- The P-functional annihilation conclusion is obtained through the
passed OZDI -> PFA direction, after prime-power admission has established
OZDI. -/
theorem pfa_of_prime_power_admission
    (hRH : ClassicalRH)
    (hCofinal : CofinalQQRH)
    (hPrimeControl : CofinalQQRHPrimePowerControl)
    (hPrimeSeparation : PrimeCoefficientSeparation) :
    FunctionalAnnihilation :=
  annihilation_of_ozdi
    (ozdi_of_prime_power_admission hRH hCofinal hPrimeControl hPrimeSeparation)

/-- Selected-input capstone. The remaining inputs are the arithmetic
prime-moment control and the finite prime-separation lemma. -/
theorem ozdi_of_selected_prime_power_admission
    (hPrimeControl : CofinalQQRHPrimePowerControl)
    (hPrimeSeparation : PrimeCoefficientSeparation) :
    _root_.OZDI.Statement :=
  ozdi_of_prime_power_admission
    cx_classicalRH cx_cofinal_qqrh hPrimeControl hPrimeSeparation

#check CofinalQQRHPrimePowerControl
#check PrimeCoefficientSeparation
#check ozdi_of_prime_power_admission
#check pfa_of_prime_power_admission
#check ozdi_of_selected_prime_power_admission

#print axioms ozdi_of_prime_power_admission
#print axioms pfa_of_prime_power_admission
#print axioms ozdi_of_selected_prime_power_admission

end FDSNOZDITransfer.PreLean.PrimePowerAdmission
