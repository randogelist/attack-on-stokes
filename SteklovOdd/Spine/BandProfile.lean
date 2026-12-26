import Spine.ProfileBounds
import Spine.ProfileOrder

/-! A finite section uses exactly the first N positive odd frequencies.
Allowing the zero polynomial keeps the variational set nonempty at N = 0. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem mass_le_oddCosRecip {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (a : ℕ →₀ ℝ) :
    bdryL2 (symArcs α 2) (baseMode 1 a) ≤
      oddCosRecip α * dirichletEnergy (baseMode 1 a) := by
  rcases (mass_nonneg (symArcs α 2) (baseMode 1 a)).eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (oddCosRecip_bounds ha).1.le (energy_nonneg _)
  rw [oddCosRecip_interior ha, le_inv_mul_iff₀ (zero_lt_one.trans_le (one_le_oddCosInf ha))]
  exact (le_div_iff₀ h).mp (oddCosInf_le h)

theorem oddCosRecip_le_of_mass {α C : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 < C)
    (h : ∀ a : ℕ →₀ ℝ, bdryL2 (symArcs α 2) (baseMode 1 a) ≤
      C * dirichletEnergy (baseMode 1 a)) :
    oddCosRecip α ≤ C := by
  have hb : 1 / C ≤ oddCosInf α := by
    apply le_csInf (oddCosValues_nonempty ha)
    rintro q ⟨a, hp, rfl⟩
    unfold oddCosQuot
    apply (div_le_div_iff₀ hc hp).mpr
    rw [one_mul, mul_comm (dirichletEnergy _)]
    exact h a
  have hi := inv_anti₀ (one_div_pos.mpr hc) hb
  rw [one_div, inv_inv] at hi
  rw [oddCosRecip_interior ha]
  exact hi

noncomputable def bandRatio (α : ℝ) (a : ℕ →₀ ℝ) : ℝ :=
  bdryL2 (symArcs α 2) (baseMode 1 a) / dirichletEnergy (baseMode 1 a)

def bandValues (N : ℕ) (α : ℝ) : Set ℝ :=
  {z | ∃ a : ℕ →₀ ℝ, a.support ⊆ Finset.range N ∧ z = bandRatio α a}

noncomputable def bandProfile (N : ℕ) (α : ℝ) : ℝ := sSup (bandValues N α)

theorem bandValues_nonempty (N : ℕ) (α : ℝ) : (bandValues N α).Nonempty :=
  ⟨_, 0, by simp, rfl⟩

theorem bandRatio_nonneg (α : ℝ) (a : ℕ →₀ ℝ) : 0 ≤ bandRatio α a :=
  div_nonneg (mass_nonneg _ _) (energy_nonneg _)

theorem bandRatio_le {α C : ℝ} {a : ℕ →₀ ℝ} (hc : 0 ≤ C)
    (h : bdryL2 (symArcs α 2) (baseMode 1 a) ≤ C * dirichletEnergy (baseMode 1 a)) :
    bandRatio α a ≤ C := by
  rcases (energy_nonneg (baseMode 1 a)).eq_or_lt with he | he
  · rw [bandRatio, ← he, div_zero]
    exact hc
  exact (div_le_iff₀ he).mpr h

theorem bandValues_bdd (N : ℕ) (α : ℝ) : BddAbove (bandValues N α) := by
  refine ⟨1, ?_⟩
  rintro z ⟨a, _, rfl⟩
  apply bandRatio_le zero_le_one
  rw [one_mul]
  exact mass_baseMode_le_energy (fun _ hx => hx.1) a

theorem bandRatio_le_bandProfile {N : ℕ} {a : ℕ →₀ ℝ}
    (ha : a.support ⊆ Finset.range N) (α : ℝ) :
    bandRatio α a ≤ bandProfile N α :=
  le_csSup (bandValues_bdd N α) ⟨a, ha, rfl⟩

theorem bandProfile_nonneg (N : ℕ) (α : ℝ) : 0 ≤ bandProfile N α :=
  (bandRatio_nonneg α 0).trans (bandRatio_le_bandProfile (by simp) α)

theorem bandProfile_le_of_mass {N : ℕ} {α C : ℝ} (hc : 0 ≤ C)
    (h : ∀ a : ℕ →₀ ℝ, a.support ⊆ Finset.range N →
      bdryL2 (symArcs α 2) (baseMode 1 a) ≤ C * dirichletEnergy (baseMode 1 a)) :
    bandProfile N α ≤ C := by
  apply csSup_le (bandValues_nonempty N α)
  rintro z ⟨a, ha, rfl⟩
  exact bandRatio_le hc (h a ha)

theorem mass_le_bandProfile {N : ℕ} {a : ℕ →₀ ℝ}
    (ha : a.support ⊆ Finset.range N) (α : ℝ) :
    bdryL2 (symArcs α 2) (baseMode 1 a) ≤
      bandProfile N α * dirichletEnergy (baseMode 1 a) := by
  rcases (energy_nonneg (baseMode 1 a)).eq_or_lt with he | he
  · rw [← he, mul_zero, he]
    exact mass_baseMode_le_energy (fun _ hx => hx.1) a
  exact (div_le_iff₀ he).mp (bandRatio_le_bandProfile ha α)

theorem bandProfile_le_oddCosRecip (N : ℕ) {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    bandProfile N α ≤ oddCosRecip α :=
  bandProfile_le_of_mass (oddCosRecip_bounds ha).1.le (fun a _ => mass_le_oddCosRecip ha a)

theorem bandProfile_mono (α : ℝ) : Monotone (fun N => bandProfile N α) := by
  intro M N h
  exact bandProfile_le_of_mass (bandProfile_nonneg _ _)
    (fun _ ha => mass_le_bandProfile (Finset.Subset.trans ha (Finset.range_mono h)) α)

theorem bandProfile_mono_fraction (N : ℕ) : Monotone (bandProfile N) := by
  intro α β h
  apply bandProfile_le_of_mass (bandProfile_nonneg N β)
  intro a ha
  exact (bdryL2_symArcs_mono 2 (baseMode 1 a) h).trans (mass_le_bandProfile ha β)

end SteklovOdd
