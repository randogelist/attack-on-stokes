import CX_01_OZDI.Spine.S03_LocalFunctional

noncomputable section
namespace CX01OZDI

def FunctionalAnnihilation : Prop :=
  ∀ p : Poly, Relation p → ∀ z : ℂ, PFunctional p z = 0

theorem relation_zero_of_ozdi (h : OZDI.Statement) (p : Poly)
    (hp : Relation p) : p = 0 := by
  have hi : Function.Injective evalP := by
    simpa [OZDI.Statement, AlgebraicIndependent, evalP] using h
  apply hi
  simpa [Relation] using hp

theorem annihilation_of_ozdi (h : OZDI.Statement) : FunctionalAnnihilation := by
  intro p hp z
  have hz := relation_zero_of_ozdi h p hp
  subst p
  simp [PFunctional, coefficient, gradient]

theorem rigidity_of_annihilation (h : FunctionalAnnihilation) : FunctionalRigidity := by
  intro p hp z _
  rw [h p hp z, h p hp Complex.I]
end CX01OZDI
