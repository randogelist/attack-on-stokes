import CX_01_OZDI.Spine.R04l_FunctionalIdentification
import CX_01_OZDI.Spine.R05_FunctionalAnnihilation

noncomputable section
namespace CX01OZDI

-- Candidate implementation, not elaborated.
def UpperAnnihilation : Prop :=
  ∀ p : Poly, Relation p → ∀ z : ℂ, 0 < z.im → PFunctional p z = 0

theorem upper_annihilation_of_generating (h : OZDI.Statement) :
    UpperAnnihilation := by
  intro p hp z hz
  exact generatingDerivation_relation_zero h z hz p hp

theorem rigidity_of_upper_annihilation (h : UpperAnnihilation) :
    FunctionalRigidity := by
  intro p hp z hz
  rw [h p hp z hz, h p hp Complex.I (by simp)]

theorem upper_annihilation_of_full (h : FunctionalAnnihilation) :
    UpperAnnihilation := by
  intro p hp z hz
  exact h p hp z

end CX01OZDI
