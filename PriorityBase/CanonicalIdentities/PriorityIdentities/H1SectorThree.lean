import PriorityIdentities.H1SectorPartition
import MethbokeAddon.QuasiFeffermanA.SixSectors

namespace PriorityIdentities.H1SectorPartition

open MethbokeAddon.QuasiFeffermanA

/-- Axis order in the original numbering of the six three-dimensional sectors. -/
def sixAxes : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

noncomputable def sixOrder (i : Fin 6) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (sixAxes i) (by fin_cases i <;> decide)

@[simp] theorem sixOrder_apply (i : Fin 6) (j : Fin 3) : sixOrder i j = sixAxes i j := rfl

/-- Distinct labels give distinct lists of axes. -/
theorem sixOrder_injective : Function.Injective sixOrder := by
  intro i j h
  have he : sixAxes i = sixAxes j := funext (fun k => DFunLike.congr_fun h k)
  exact (by decide : Function.Injective sixAxes) he

/-- The six native labels enumerate every permutation of the three axes. -/
theorem sixOrder_bijective : Function.Bijective sixOrder := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨sixOrder_injective, by simp [Fintype.card_perm]; decide⟩

private theorem pairwise_three (r : Fin 3 → Fin 3 → Prop) :
    (∀ i j, i < j → r i j) ↔ r 0 1 ∧ r 0 2 ∧ r 1 2 := by
  constructor
  · intro h
    exact ⟨h 0 1 (by decide), h 0 2 (by decide), h 1 2 (by decide)⟩
  · rintro ⟨h01, h02, h12⟩ i j hij
    fin_cases i <;> fin_cases j <;> first | exact h01 | exact h02 | exact h12 | exact (by decide : ¬ _) hij | contradiction

private def before (x : Fin 3 → ℝ) (i j : Fin 3) : Prop :=
  if i < j then |x j| ≤ |x i| else |x j| < |x i|

private theorem before_iff (x : Fin 3 → ℝ) (i j : Fin 3) :
    before x i j ↔ (|x j| < |x i| ∨ |x j| = |x i| ∧ i < j) := by
  by_cases h : i < j
  · simp only [before, h, if_true, and_true, le_iff_lt_or_eq]
  · simp only [before, h, if_false, and_false, or_false]

/-- Every original cone, including its tie faces, is the corresponding permutation fiber. -/
theorem mem_sixSector_iff_sectorIndex (i : Fin 6) (ξ : Space) :
    ξ ∈ sixSector i ↔ sectorIndex (fun j => ξ j) = sixOrder i := by
  rw [sectorIndex_eq_iff, pairwise_three]
  simp only [← before_iff]
  fin_cases i
  · change |ξ 1| ≤ |ξ 0| ∧ |ξ 2| ≤ |ξ 1| ↔
      |ξ 1| ≤ |ξ 0| ∧ |ξ 2| ≤ |ξ 0| ∧ |ξ 2| ≤ |ξ 1|
    grind
  · change |ξ 2| ≤ |ξ 0| ∧ |ξ 1| < |ξ 2| ↔
      |ξ 2| ≤ |ξ 0| ∧ |ξ 1| ≤ |ξ 0| ∧ |ξ 1| < |ξ 2|
    grind
  · change |ξ 0| < |ξ 1| ∧ |ξ 2| ≤ |ξ 0| ↔
      |ξ 0| < |ξ 1| ∧ |ξ 2| ≤ |ξ 1| ∧ |ξ 2| ≤ |ξ 0|
    grind
  · change |ξ 2| ≤ |ξ 1| ∧ |ξ 0| < |ξ 2| ↔
      |ξ 2| ≤ |ξ 1| ∧ |ξ 0| < |ξ 1| ∧ |ξ 0| < |ξ 2|
    grind
  · change |ξ 0| < |ξ 2| ∧ |ξ 1| ≤ |ξ 0| ↔
      |ξ 0| < |ξ 2| ∧ |ξ 1| < |ξ 2| ∧ |ξ 1| ≤ |ξ 0|
    grind
  · change |ξ 1| < |ξ 2| ∧ |ξ 0| < |ξ 1| ↔
      |ξ 1| < |ξ 2| ∧ |ξ 0| < |ξ 2| ∧ |ξ 0| < |ξ 1|
    grind

end PriorityIdentities.H1SectorPartition
