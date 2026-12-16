import CX_01_OZDI.Spine.R05_FunctionalAnnihilation

noncomputable section
namespace CX01OZDI

def reflect (E : ℂ → ℂ) (z : ℂ) : ℂ := star (E (star z))
def WeakHB (E : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 0 < z.im → ‖reflect E z‖ ≤ ‖E z‖
def DualWeakHB (S : ℂ → ℂ) : Prop :=
  ∀ p : Poly, Relation p →
    WeakHB (fun z => S z * (1 + Complex.I * PFunctional p z)) ∧
    WeakHB (fun z => S z * (1 - Complex.I * PFunctional p z))

-- Only the weak modulus inequalities; no assertion of entire HB membership.
theorem dual_weak_hb_of_annihilation (S : ℂ → ℂ)
    (hS : ∀ z, reflect S z = S z)
    (h : FunctionalAnnihilation) : DualWeakHB S := by
  intro p hp
  have hz : ∀ z, PFunctional p z = 0 := h p hp
  constructor <;> intro z _ <;> simp [reflect, hz, show star (S (star z)) = S z from hS z]

theorem dual_weak_hb_of_ozdi (S : ℂ → ℂ)
    (hS : ∀ z, reflect S z = S z)
    (h : OZDI.Statement) : DualWeakHB S :=
  dual_weak_hb_of_annihilation S hS (annihilation_of_ozdi h)
end CX01OZDI
