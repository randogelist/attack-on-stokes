import CX_01_OZDI.Spine.R05_FunctionalAnnihilation

noncomputable section
namespace CX01OZDI

-- Polynomial-level transport, with values in C. No fraction-field API assumed.
def EvalImage := Set.range evalP

def evalImageMap (p : Poly) : EvalImage := ⟨evalP p, ⟨p, rfl⟩⟩

theorem evalP_injective (h : OZDI.Statement) : Function.Injective evalP := by
  simpa [OZDI.Statement, AlgebraicIndependent, evalP] using h

def evalImageEquiv (h : OZDI.Statement) : Poly ≃ EvalImage :=
  Equiv.ofBijective evalImageMap ⟨by
    intro p q hpq
    exact evalP_injective h (congrArg Subtype.val hpq), by
    rintro ⟨z, p, rfl⟩
    exact ⟨p, rfl⟩⟩

def transportedPartial (h : OZDI.Statement) (i : Index) (v : EvalImage) : EvalImage :=
  evalImageMap (MvPolynomial.pderiv i ((evalImageEquiv h).symm v))

theorem transportedPartial_eval (h : OZDI.Statement) (i : Index) (p : Poly) :
    transportedPartial h i (evalImageMap p) = evalImageMap (MvPolynomial.pderiv i p) := by
  change evalImageMap (MvPolynomial.pderiv i ((evalImageEquiv h).symm ((evalImageEquiv h) p))) = _
  rw [Equiv.symm_apply_apply]

def transportedFunctional (h : OZDI.Statement) (z : ℂ) (v : EvalImage) : ℂ :=
  PFunctional ((evalImageEquiv h).symm v) z

theorem transportedFunctional_eval (h : OZDI.Statement) (z : ℂ) (p : Poly) :
    transportedFunctional h z (evalImageMap p) = PFunctional p z := by
  change PFunctional ((evalImageEquiv h).symm ((evalImageEquiv h) p)) z = _
  rw [Equiv.symm_apply_apply]

end CX01OZDI
