import CollatzDeltaOne.FixedCut.Spine.Threshold

/-! Density one tests every rational strictly below the drift.
The comparison at a selected depth is entirely rational. -/
namespace CollatzDeltaOne.FixedCut
open Filter Topology
set_option autoImplicit false

def level (t : ℕ) : ℚ := ∑ n ∈ Inverse.layer t, (n : ℚ)⁻¹

def FullTest : Prop :=
  ∀ q : ℚ, (q : ℝ) < drift → ∀ N : ℕ, ∃ t ≥ N, q < level t

private theorem cmp (q : ℚ) (t : ℕ) :
    q < level t ↔ (q : ℝ) < Inverse.mass t := by
  have he : (level t : ℝ) = Inverse.mass t := by
    unfold level Inverse.mass
    push_cast
    <;> rfl
  rw [← he]
  norm_cast

theorem full_test_iff : FullTest ↔ Reaches Inverse.mass drift := by
  constructor
  · intro test ε he N
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (sub_lt_self drift he)
    obtain ⟨t,ht,hu⟩ := test q hq' N
    exact ⟨t,ht,(hq.trans ((cmp q t).mp hu)).le⟩
  · intro test q hq N
    let ε := (drift - (q : ℝ)) / 2
    have he : 0 < ε := half_pos (sub_pos.mpr hq)
    have hlt : (q : ℝ) < drift - ε := by dsimp [ε]; linarith only [hq]
    obtain ⟨t,ht,hu⟩ := test ε he N
    exact ⟨t,ht,(cmp q t).mpr (hlt.trans_le hu)⟩

theorem density_one_iff : Tendsto share atTop (𝓝 1) ↔ FullTest := by
  obtain ⟨δ,_,hu,ht,hb⟩ := thresholds
  have h := hb 1
  rw [one_mul, ← full_test_iff] at h
  constructor
  · intro h1
    exact h.mp (tendsto_nhds_unique h1 ht).le
  · intro hf
    have he : δ = 1 := le_antisymm hu (h.mpr hf)
    rwa [he] at ht

end CollatzDeltaOne.FixedCut
