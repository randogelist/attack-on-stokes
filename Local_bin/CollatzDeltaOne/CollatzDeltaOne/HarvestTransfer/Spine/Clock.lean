import CollatzDeltaOne.HarvestTransfer.Spine.Constants
namespace CollatzDeltaOne.HarvestTransfer
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 200000

def byTime (T x : ℕ) : Prop := ∃ k : ℕ, k ≤ T ∧ step^[k] x = 1

def deadline (N : ℕ) : ℕ := ⌊(3 / Real.log (4/3)) * Real.log N⌋₊

theorem reaches_of_byTime {t x : ℕ} (h : byTime t x) : reachesOne x :=
  let ⟨k, _, hk⟩ := h
  ⟨k, hk⟩

end
end CollatzDeltaOne.HarvestTransfer
