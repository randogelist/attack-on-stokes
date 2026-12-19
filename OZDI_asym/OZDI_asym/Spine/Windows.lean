import OZDI_asym.Spine.Leading
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finset.Card

/-! A fixed finite family has a common tail. Every interval loses at most C shifts. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym

open Filter

def Clears (S : Finset Test) (r : ℕ) : Prop :=
  ∀ P ∈ S, P ≠ 0 → point r ^ r < ‖value P r‖

theorem finite_tail (S : Finset Test) :
    ∀ᶠ r : ℕ in atTop, Clears S r := by
  classical
  unfold Clears
  apply (eventually_all_finset S
    (p := fun P r => P ≠ 0 → point r ^ r < ‖value P r‖)).mpr
  intro P _
  by_cases hp : P = 0
  · exact Eventually.of_forall fun _ h => False.elim (h hp)
  · exact (eventual_margin hp).mono fun _ h _ => h

/-- Count failures at the positive shifts u+1 through u+N inclusive. -/
def failures (S : Finset Test) (u N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (fun j => ¬ Clears S (u + j + 1))).card

theorem tail_and_windows (S : Finset Test) :
    ∃ C : ℕ, (∀ r ≥ C, Clears S r) ∧ (∀ u N : ℕ, failures S u N ≤ C) := by
  classical
  obtain ⟨C, hC⟩ := eventually_atTop.mp (finite_tail S)
  refine ⟨C, hC, fun u N => ?_⟩
  unfold failures
  rw [← Finset.card_range C]
  apply Finset.card_le_card
  intro j hj
  apply Finset.mem_range.mpr
  by_contra! hge
  exact (Finset.mem_filter.mp hj).2 (hC (u + j + 1) (by omega))

end Secondgen.Admission.OZDIAsym

end
