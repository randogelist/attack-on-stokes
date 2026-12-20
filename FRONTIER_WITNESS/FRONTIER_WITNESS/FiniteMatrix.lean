import FRONTIER_WITNESS.Spine.Placement
import FRONTIER_WITNESS.Spine.Window16

/-! The exact matrices use only the sixteen integers and their logarithmic
positions. No predecessor theory or primality certificates enter this module. -/
noncomputable section
namespace FrontierWitness
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder

def scale16 : ℝ := 2^50
def V16 := frame scale16 nodes
def C16 := centeredJet scale16 nodes

theorem finite_cells : FineCells scale16 nodes := by
  unfold FineCells InCells
  intro j
  simpa only [scale16, Nat.cast_ofNat] using nodes_cells j

theorem FRONTIER_WITNESS_FINITE_MATRICES : Loewner16 V16 ∧ JetBounds C16 :=
  FRONTIER_WITNESS_GRID finite_cells

theorem FRONTIER_WITNESS_FOURIER : Loewner16 V16 :=
  FRONTIER_WITNESS_FINITE_MATRICES.1

theorem FRONTIER_WITNESS_JET : (1:ℝ)/2^479 < |C16.det| ∧ SigmaBound C16 :=
  FRONTIER_WITNESS_FINITE_MATRICES.2

theorem FRONTIER_WITNESS_SIGMA (v : Fin 16 → ℝ) :
    ((1 : ℝ) / 2^526) * Real.sqrt (∑ i, (v i)^2) ≤
      Real.sqrt (∑ i, ((C16 *ᵥ v) i)^2) := by
  obtain ⟨hl, hh, _⟩ := jet_spacing (X := scale16) (r := nodes) finite_cells
  exact sigma_explicit C16 (jet_entry_bound hl hh) FRONTIER_WITNESS_JET.1 v

theorem FRONTIER_WITNESS_INJECTIVE : Function.Injective C16.mulVec :=
  centered_injective finite_cells

theorem FRONTIER_WITNESS_ENERGY (v : Fin 16 → ℝ) :
    ((1 : ℝ) / 2^1052) * (∑ i, (v i)^2) ≤ ∑ i, ((C16 *ᵥ v) i)^2 :=
  centered_energy finite_cells v

end FrontierWitness
end
