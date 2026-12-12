import Mathlib

/-! Exact integer conventions for the strict 10r/3 endpoint. -/
noncomputable section
namespace UniformOddZeta

def width (r : ℕ) := 7 * r / 6
def cutoff (r : ℕ) := r + 2 * width r + 2
def ratio (r : ℕ) : ℝ := (cutoff r : ℝ) / (r : ℝ)

def Window (r s : ℕ) : Prop := Odd s ∧ r + 2 ≤ s ∧ 3 * s < 10 * r

theorem cutoff_spec (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    Odd (cutoff r) ∧ 3 * (cutoff r - 2) < 10 * r ∧
    10 * r < 3 * cutoff r ∧ cutoff r ≤ 4 * r ∧ 1 ≤ width r := by
  obtain ⟨a, ha⟩ := hr
  unfold cutoff width
  refine ⟨⟨a + 7 * r / 6 + 1, by omega⟩, ?_⟩
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem ratio_spec (r : ℕ) (hr : Odd r) (h3 : 3 ≤ r) :
    10 / 3 ≤ ratio r ∧ ratio r ≤ 4 := by
  obtain ⟨_, _, hlow, hupp, _⟩ := cutoff_spec r hr h3
  have hp : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hl : (10 : ℝ) * r < 3 * (cutoff r : ℝ) := by exact_mod_cast hlow
  have hu : (cutoff r : ℝ) ≤ 4 * r := by exact_mod_cast hupp
  unfold ratio
  constructor
  · apply (le_div_iff₀ hp).mpr
    linarith only [hl]
  · exact (div_le_iff₀ hp).mpr hu

theorem window_iff (r s : ℕ) (hr : Odd r) :
    Window r s ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ width r ∧ s = r + 2 * j := by
  obtain ⟨a, ha⟩ := hr
  unfold Window width
  constructor
  · rintro ⟨⟨b, hb⟩, hs, hu⟩
    exact ⟨b - a, by omega, by omega, by omega⟩
  · rintro ⟨j, hj, hj', hs⟩
    exact ⟨⟨a + j, by omega⟩, by omega, by omega⟩

theorem window_finset (r s : ℕ) (hr : Odd r) :
    s ∈ (Finset.Icc (r + 2) (cutoff r - 2)).filter Odd ↔ Window r s := by
  rw [Finset.mem_filter, Finset.mem_Icc]
  obtain ⟨a, ha⟩ := hr
  unfold Window cutoff width
  constructor
  · rintro ⟨⟨h, h'⟩, hs⟩
    exact ⟨hs, h, by omega⟩
  · rintro ⟨⟨b, hb⟩, h, h'⟩
    exact ⟨⟨h, by omega⟩, ⟨b, hb⟩⟩

theorem window_subset_six (r s : ℕ) (hs : Window r s) :
    s ∈ (Finset.Icc (r + 2) (6 * r - 1)).filter Odd := by
  obtain ⟨ho, hl, hu⟩ := hs
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hl, by omega⟩, ho⟩

end UniformOddZeta
