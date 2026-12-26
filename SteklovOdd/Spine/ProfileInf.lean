import Spine.ModeDefs
import Spine.DiagonalTrials

/-! Infimum over odd cosine profiles on two arcs. No attainment assumption
or identification with the first Steklov eigenvalue enters here. -/

namespace SteklovOdd

open MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

noncomputable def oddCosQuot (α : ℝ) (a : ℕ →₀ ℝ) : ℝ :=
  dirichletEnergy (baseMode 1 a) / bdryL2 (symArcs α 2) (baseMode 1 a)

def oddCosValues (α : ℝ) : Set ℝ :=
  {q | ∃ a : ℕ →₀ ℝ, 0 < bdryL2 (symArcs α 2) (baseMode 1 a) ∧ q = oddCosQuot α a}

noncomputable def oddCosInf (α : ℝ) : ℝ := sInf (oddCosValues α)

theorem volume_two_arcs_pos {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < volume (symArcs α 2) := by
  have hpos : 0 < Real.pi * α / 2 := div_pos (mul_pos Real.pi_pos ha.1) zero_lt_two
  have hsub : Set.Ioo (0 : ℝ) (Real.pi * α / 2) ⊆ symArcs α 2 := by
    intro x hx
    have hlt : Real.pi * α < Real.pi * 1 := mul_lt_mul_of_pos_left ha.2 Real.pi_pos
    have hbound : Real.pi * α / 2 < 2 * Real.pi := by linarith [Real.pi_pos]
    refine ⟨⟨hx.1.le, hx.2.trans hbound⟩, (0 : ℤ), ?_⟩
    simpa only [Int.cast_zero, mul_zero, zero_div, sub_zero, abs_of_pos hx.1,
      Nat.cast_ofNat] using hx.2.le
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr hpos

theorem oddCos_single_mass_pos {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    0 < bdryL2 (symArcs α 2) (baseMode 1 (Finsupp.single 0 1)) := by
  apply mass_pos_of_trigEval_ne_zero (Γ := symArcs α 2) (fun _ hx => hx.1)
    (volume_two_arcs_pos ha)
  intro hz
  have h : trigEval (baseMode 1 (Finsupp.single 0 1)) 0 = 1 := by
    simp [baseMode, modeCoeffs, trigEval, Finsupp.sum]
  exact one_ne_zero (h.symm.trans (congrFun hz 0))

theorem oddCosValues_nonempty {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1) :
    (oddCosValues α).Nonempty :=
  ⟨oddCosQuot α (Finsupp.single 0 1), Finsupp.single 0 1, oddCos_single_mass_pos ha, rfl⟩

theorem oddCosQuot_nonneg (α : ℝ) (a : ℕ →₀ ℝ) : 0 ≤ oddCosQuot α a :=
  div_nonneg (energy_nonneg _) (mass_nonneg _ _)

theorem oddCosValues_bddBelow (α : ℝ) : BddBelow (oddCosValues α) := by
  refine ⟨0, ?_⟩
  rintro q ⟨a, _, rfl⟩
  exact oddCosQuot_nonneg α a

theorem oddCosInf_nonneg (α : ℝ) : 0 ≤ oddCosInf α := by
  unfold oddCosInf
  apply Real.sInf_nonneg
  rintro q ⟨a, _, rfl⟩
  exact oddCosQuot_nonneg α a

theorem oddCosInf_le {α : ℝ} {a : ℕ →₀ ℝ}
    (hp : 0 < bdryL2 (symArcs α 2) (baseMode 1 a)) :
    oddCosInf α ≤ oddCosQuot α a :=
  csInf_le (oddCosValues_bddBelow α) ⟨a, hp, rfl⟩

theorem exists_oddCosQuot_lt {α : ℝ} (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    {L : ℝ} (h : oddCosInf α < L) :
    ∃ a : ℕ →₀ ℝ, 0 < bdryL2 (symArcs α 2) (baseMode 1 a) ∧ oddCosQuot α a < L := by
  obtain ⟨q, ⟨a, hp, rfl⟩, hq⟩ := exists_lt_of_csInf_lt (oddCosValues_nonempty ha) h
  exact ⟨a, hp, hq⟩

end SteklovOdd
