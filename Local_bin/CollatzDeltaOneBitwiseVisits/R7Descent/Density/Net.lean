-- Modified for the r7 source package. The module path and internal imports
-- use R7Descent in place of Level.Descent. The declarations are unchanged.
module

public import R7Descent.Density.Window
public import R7Descent.Density.Sum
public import R7Descent.Density.Remainder

/-! A bound at the starting scale for every label with the given interval budget. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset

theorem starting_net {F : ℕ → Prop} {A : ℝ} (hf : Stable F) (budget : BandCost F A) :
    ∑ k ∈ Ico 87000 117000, net F firstScale k ≤ A + 0.064 := by
  have hs := pay_sources hf budget ((range (span 2340000)).filter Odd) (by
    intro x hx
    exact ⟨(mem_filter.mp hx).2, (mem_range.mp (mem_filter.mp hx).1).trans_le span_max⟩)
  rw [← received, initial] at hs
  linarith only [hs, residue_cost F]

end CollatzLocal.Descent
end
