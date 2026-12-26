import Spine.ModeMass
import Spine.ModeEnergy
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin

/-! A real basis with two unmodulated entries and two entries per shift. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

variable {r i j k : ℕ} {Γ : Set ℝ} {p v : TrigPoly}

/-- Simultaneous off-diagonal vanishing for the two real forms. -/
def PairZero (Γ : Set ℝ) (p v : TrigPoly) : Prop :=
  massPair Γ p v = 0 ∧ energyPair p v = 0

theorem PairZero.symm (h : PairZero Γ p v) : PairZero Γ v p := by
  unfold PairZero
  rw [massPair_comm, energyPair_comm]
  exact h

theorem base_shift_orthogonal (α : ℝ) (hj : 0 < j) (hjr : j < r) (a : ℕ →₀ ℝ) :
    PairZero (symArcs α (2 * r)) (baseMode r a) (cosMode r a j) ∧
    PairZero (symArcs α (2 * r)) (baseMode r a) (sinMode r a j) := by
  have hc := mode_mass_block α (Nat.zero_le j) hj hjr a
  have hzero (x : ℝ) : trigEval (cosMode r a 0) x = trigEval (baseMode r a) x := by
    rw [eval_cosMode (hj.trans hjr), Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
  have h (u : TrigPoly) : massPair (symArcs α (2 * r)) (cosMode r a 0) u =
      massPair (symArcs α (2 * r)) (baseMode r a) u := by
    simp only [massPair, hzero]
  simp only [h, if_neg hj.ne, zero_div] at hc
  exact ⟨⟨hc.1, energyPair_baseMode_cosMode hj hjr a⟩,
    ⟨hc.2.2.1, energyPair_baseMode_sinMode r a j⟩⟩

theorem same_shift_mass (α : ℝ) (hi : 0 < i) (hir : i < r) (a : ℕ →₀ ℝ) :
    let Γ := symArcs α (2 * r)
    bdryL2 Γ (cosMode r a i) = bdryL2 Γ (baseMode r a) / 2 ∧
      bdryL2 Γ (sinMode r a i) = bdryL2 Γ (baseMode r a) / 2 := by
  have h := mode_mass_block α (le_refl i) hi hir a
  simpa only [massPair_self, ↓reduceIte] using And.intro h.1 h.2.1

theorem distinct_shift_orthogonal (α : ℝ) (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (hne : i ≠ j) (a : ℕ →₀ ℝ) :
    let Γ := symArcs α (2 * r)
    PairZero Γ (cosMode r a i) (cosMode r a j) ∧
      PairZero Γ (sinMode r a i) (sinMode r a j) := by
  refine ⟨⟨?_, energyPair_cosMode_cosMode hi hir hj hjr hne a⟩,
    ⟨?_, energyPair_sinMode_sinMode hi hir hj hjr hne a⟩⟩
  · rcases le_total i j with hij | hji
    · simpa only [if_neg hne, zero_div] using (mode_mass_block α hij hj hjr a).1
    · rw [massPair_comm]
      simpa only [if_neg hne.symm, zero_div] using (mode_mass_block α hji hi hir a).1
  · rcases le_total i j with hij | hji
    · simpa only [if_neg hne, zero_div] using (mode_mass_block α hij hj hjr a).2.1
    · rw [massPair_comm]
      simpa only [if_neg hne.symm, zero_div] using (mode_mass_block α hji hi hir a).2.1

theorem mixed_shift_orthogonal (α : ℝ) (hi : 0 < i) (hir : i < r)
    (hj : 0 < j) (hjr : j < r) (a : ℕ →₀ ℝ) :
    PairZero (symArcs α (2 * r)) (cosMode r a i) (sinMode r a j) := by
  refine ⟨?_, energyPair_cosMode_sinMode r a i j⟩
  rcases le_total i j with hij | hji
  · exact (mode_mass_block α hij hj hjr a).2.2.1
  · rw [massPair_comm]
    exact (mode_mass_block α hji hi hir a).2.2.2

abbrev ModeIndex (r : ℕ) := Option (Option (Fin (r - 1) ⊕ Fin (r - 1)))

theorem card_modeIndex (hr : 0 < r) : Fintype.card (ModeIndex r) = 2 * r := by
  simp only [ModeIndex, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  omega

noncomputable def realMode (r : ℕ) (a : ℕ →₀ ℝ) : ModeIndex r → TrigPoly
  | none => oneMode
  | some none => baseMode r a
  | some (some (.inl i)) => cosMode r a (i.val + 1)
  | some (some (.inr i)) => sinMode r a (i.val + 1)

private theorem shift_lt (i : Fin (r - 1)) : i.val + 1 < r := by omega

theorem realMode_orthogonal (α : ℝ) (hr : 0 < r) (a : ℕ →₀ ℝ)
    (x y : ModeIndex r) (hne : x ≠ y) :
    PairZero (symArcs α (2 * r)) (realMode r a x) (realMode r a y) := by
  have h₀ (z : Option (Fin (r - 1) ⊕ Fin (r - 1))) :
      PairZero (symArcs α (2 * r)) oneMode (realMode r a (some z)) := by
    refine ⟨?_, energyPair_oneMode _⟩
    rcases z with _ | (i | j)
    · exact massPair_oneMode_baseMode α hr a
    · exact massPair_oneMode_cosMode α (shift_lt i) a
    · exact massPair_oneMode_sinMode α (shift_lt j) a
  have h₁ (z : Fin (r - 1) ⊕ Fin (r - 1)) :
      PairZero (symArcs α (2 * r)) (baseMode r a) (realMode r a (some (some z))) := by
    rcases z with i | i
    · exact (base_shift_orthogonal α (Nat.succ_pos _) (shift_lt i) a).1
    · exact (base_shift_orthogonal α (Nat.succ_pos _) (shift_lt i) a).2
  rcases x with _ | x <;> rcases y with _ | y
  · exact (hne rfl).elim
  · exact h₀ y
  · exact (h₀ x).symm
  rcases x with _ | x <;> rcases y with _ | y
  · exact (hne rfl).elim
  · exact h₁ y
  · exact (h₁ x).symm
  rcases x with i | i <;> rcases y with j | j
  · have h : i.val + 1 ≠ j.val + 1 := fun e => hne (by rw [show i = j from Fin.ext (Nat.add_right_cancel e)])
    exact (distinct_shift_orthogonal α (Nat.succ_pos _) (shift_lt i) (Nat.succ_pos _)
      (shift_lt j) h a).1
  · exact mixed_shift_orthogonal α (Nat.succ_pos _) (shift_lt i) (Nat.succ_pos _) (shift_lt j) a
  · exact (mixed_shift_orthogonal α (Nat.succ_pos _) (shift_lt j) (Nat.succ_pos _) (shift_lt i) a).symm
  · have h : i.val + 1 ≠ j.val + 1 := fun e => hne (by rw [show i = j from Fin.ext (Nat.add_right_cancel e)])
    exact (distinct_shift_orthogonal α (Nat.succ_pos _) (shift_lt i) (Nat.succ_pos _)
      (shift_lt j) h a).2

end SteklovOdd
