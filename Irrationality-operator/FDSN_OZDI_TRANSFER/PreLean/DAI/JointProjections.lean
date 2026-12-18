import OZDI.Spine.Receiver
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

/-!
# Downstream projections of OZDI

These statements assume just the numerical OZDI receiver. They do not
import the PNT-DAI arithmetic gates or claim that OZDI has been proved.
The zeroth-derivative slice is precisely zeta at 3, 5, 7, ... .
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.DAI

universe u

/-- Every injectively indexed subfamily of the odd-zeta jet remains
algebraically independent over the rationals. -/
theorem ozdi_injective_subfamily (h : OZDI.Statement) {I : Type u}
    (f : I → ℕ × ℕ) (hf : Function.Injective f) :
    AlgebraicIndependent ℚ (OZDI.jet ∘ f) := by
  change AlgebraicIndependent ℚ OZDI.jet at h
  exact h.comp f hf

/-- For any fixed derivative order, the values across all odd
integer abscissae form an algebraically independent family. -/
theorem ozdi_derivative_order_slice (h : OZDI.Statement) (m : ℕ) :
    AlgebraicIndependent ℚ
      (fun k : ℕ => iteratedDeriv m riemannZeta (2 * (k : ℂ) + 3)) := by
  change AlgebraicIndependent ℚ (OZDI.jet ∘ (fun k : ℕ => (k, m)))
  apply ozdi_injective_subfamily h
  intro a b hab
  exact congrArg Prod.fst hab

/-- At each fixed odd integer abscissa, all derivatives form an
algebraically independent family. -/
theorem ozdi_abscissa_slice (h : OZDI.Statement) (k : ℕ) :
    AlgebraicIndependent ℚ
      (fun m : ℕ => iteratedDeriv m riemannZeta (2 * (k : ℂ) + 3)) := by
  change AlgebraicIndependent ℚ (OZDI.jet ∘ (fun m : ℕ => (k, m)))
  apply ozdi_injective_subfamily h
  intro a b hab
  exact congrArg Prod.snd hab

/-- Ordinary odd-zeta values, i.e. the derivative-order-zero slice. -/
theorem ozdi_odd_values_independent (h : OZDI.Statement) :
    AlgebraicIndependent ℚ (fun k : ℕ => riemannZeta (2 * (k : ℂ) + 3)) := by
  simpa only [iteratedDeriv_zero] using ozdi_derivative_order_slice h 0

/-- Every odd-zeta jet coordinate is individually transcendental. -/
theorem ozdi_entry_transcendental (h : OZDI.Statement) (k m : ℕ) :
    Transcendental ℚ (iteratedDeriv m riemannZeta (2 * (k : ℂ) + 3)) := by
  change AlgebraicIndependent ℚ OZDI.jet at h
  exact h.transcendental (k, m)

/-- In particular, every ordinary odd-zeta value is transcendental. -/
theorem ozdi_odd_value_transcendental (h : OZDI.Statement) (k : ℕ) :
    Transcendental ℚ (riemannZeta (2 * (k : ℂ) + 3)) := by
  simpa only [iteratedDeriv_zero] using ozdi_entry_transcendental h k 0

#print axioms ozdi_injective_subfamily
#print axioms ozdi_derivative_order_slice
#print axioms ozdi_abscissa_slice
#print axioms ozdi_odd_values_independent
#print axioms ozdi_entry_transcendental
#print axioms ozdi_odd_value_transcendental

end FDSNOZDITransfer.PreLean.DAI
