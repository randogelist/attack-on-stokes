import OZDI.Spine.Receiver

namespace RH_GRC_TO_GARH
open MvPolynomial

/-- Bounded derivative order on the actual finite variable support. -/
def LayerSupported (M : ℕ) (P : MvPolynomial (ℕ × ℕ) ℚ) : Prop :=
  ∀ i ∈ P.vars, i.2 ≤ M

/-- Polynomial formulation of the derivative layer, using the native jet. -/
def Layer (M : ℕ) : Prop :=
  ∀ P Q : MvPolynomial (ℕ × ℕ) ℚ,
    LayerSupported M P → LayerSupported M Q →
    aeval OZDI.jet P = aeval OZDI.jet Q → P = Q

theorem finite_derivative_bound (S : Finset (ℕ × ℕ)) :
    ∃ M : ℕ, ∀ i ∈ S, i.2 ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max a.2 M, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · subst i
      exact le_max_left _ _
    · exact (hM i h).trans (le_max_right _ _)

theorem layer_mono {M N : ℕ} (h : M ≤ N) (hN : Layer N) :
    Layer M := by
  intro P Q hP hQ he
  exact hN P Q (fun i hi => (hP i hi).trans h)
    (fun i hi => (hQ i hi).trans h) he

theorem ozdi_iff_all_layers : OZDI.Statement ↔ ∀ M : ℕ, Layer M := by
  constructor
  · intro h M P Q _ _ he
    exact h he
  · intro h
    change Function.Injective (aeval OZDI.jet)
    intro P Q he
    classical
    obtain ⟨M, hM⟩ := finite_derivative_bound (P.vars ∪ Q.vars)
    exact h M P Q
      (fun i hi => hM i (Finset.mem_union.mpr (Or.inl hi)))
      (fun i hi => hM i (Finset.mem_union.mpr (Or.inr hi))) he

theorem ordinary_layer (h : OZDI.Statement) : Layer 0 :=
  ozdi_iff_all_layers.mp h 0

#print axioms finite_derivative_bound
#print axioms layer_mono
#print axioms ozdi_iff_all_layers
#print axioms ordinary_layer
end RH_GRC_TO_GARH
