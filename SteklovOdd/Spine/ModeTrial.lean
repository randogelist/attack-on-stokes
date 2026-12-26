import Spine.ModeGram

/-! A single odd cosine polynomial on two arcs supplies a full real trial
family on 2r arcs. No limiting eigenfunction is assumed. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

variable {α L : ℝ} {a : ℕ →₀ ℝ} {k r : ℕ}

theorem realMode_diagonal (hr : 0 < r)
    (hp : 0 < bdryL2 (symArcs α 2) (baseMode 1 a))
    (hL : (r : ℝ) * oddCosQuot α a ≤ L) (x : ModeIndex r) :
    let Γ := symArcs α (2 * r)
    let p := realMode r a x
    0 < bdryL2 Γ p ∧ dirichletEnergy p ≤ L * bdryL2 Γ p := by
  let Γ := symArcs α (2 * r)
  have hmass : 0 < bdryL2 Γ (baseMode r a) := by
    unfold Γ
    rwa [mass_baseMode_dilate α hr]
  have hbase : dirichletEnergy (baseMode r a) ≤ L * bdryL2 Γ (baseMode r a) := by
    unfold Γ
    rw [energy_baseMode hr, mass_baseMode_dilate α hr]
    apply (div_le_iff₀ hp).mp
    rw [mul_div_assoc]
    exact hL
  have hL₀ : 0 ≤ L := (mul_nonneg (Nat.cast_nonneg r) (oddCosQuot_nonneg α a)).trans hL
  have hh : dirichletEnergy (baseMode r a) / 2 ≤ L * (bdryL2 Γ (baseMode r a) / 2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hbase zero_le_two
  rcases x with _ | (_ | (i | i))
  · have h₁ := mass_oneMode_pos (Γ := Γ) (fun _ hx => hx.1) hmass
    exact ⟨h₁, energy_oneMode.le.trans (mul_nonneg hL₀ h₁.le)⟩
  · exact ⟨hmass, hbase⟩
  · have hi : i.val + 1 < r := by omega
    change 0 < bdryL2 Γ (cosMode r a (i.val + 1)) ∧
      dirichletEnergy (cosMode r a (i.val + 1)) ≤ L * bdryL2 Γ (cosMode r a (i.val + 1))
    unfold Γ
    rw [(same_shift_mass α (Nat.succ_pos _) hi a).1, energy_cosMode (Nat.succ_pos _) hi]
    exact ⟨div_pos hmass zero_lt_two, hh⟩
  · have hi : i.val + 1 < r := by omega
    change 0 < bdryL2 Γ (sinMode r a (i.val + 1)) ∧
      dirichletEnergy (sinMode r a (i.val + 1)) ≤ L * bdryL2 Γ (sinMode r a (i.val + 1))
    unfold Γ
    rw [(same_shift_mass α (Nat.succ_pos _) hi a).2, energy_sinMode (Nat.succ_pos _) hi]
    exact ⟨div_pos hmass zero_lt_two, hh⟩

/-- This witness uses exactly 1, h, h cos(jθ), h sin(jθ) for 1 ≤ j < r. -/
theorem orthogonalTrial_of_oddCos (hr : 0 < r) (hk : k + 1 = 2 * r)
    (hp : 0 < bdryL2 (symArcs α 2) (baseMode 1 a))
    (hL : (r : ℝ) * oddCosQuot α a ≤ L) :
    ∃ u : Fin (k + 1) → TrigPoly, OrthogonalTrial (symArcs α (k + 1)) u L := by
  let e : Fin (k + 1) ≃ ModeIndex r :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_modeIndex hr, hk])
  have hz (i j : Fin (k + 1)) (h : i ≠ j) :=
    realMode_orthogonal α hr a (e i) (e j) (e.injective.ne h)
  have hd (i : Fin (k + 1)) := realMode_diagonal hr hp hL (e i)
  refine ⟨fun i => realMode r a (e i), ?_⟩
  rw [show symArcs α (k + 1) = symArcs α (2 * r) by rw [hk]]
  exact ⟨fun i j h => (hz i j h).1, fun i j h => (hz i j h).2,
    fun i => (hd i).1, fun i => (hd i).2⟩

theorem orthogonalTrials_of_oddCosInf (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hr : 0 < r) (hk : k + 1 = 2 * r) (hb : (r : ℝ) * oddCosInf α ≤ L)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ u : Fin (k + 1) → TrigPoly, OrthogonalTrial (symArcs α (k + 1)) u (L + ε) := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  obtain ⟨a, hp, hq⟩ := exists_oddCosQuot_lt ha
    (lt_add_of_pos_right _ (div_pos hε hr'))
  have h := mul_lt_mul_of_pos_left hq hr'
  rw [mul_add, mul_div_cancel₀ _ hr'.ne'] at h
  exact orthogonalTrial_of_oddCos hr hk hp (h.le.trans (add_le_add hb le_rfl))

/-- Unconditional upper estimate for the literal trigonometric min–max. -/
theorem steklovEig_upper_oddCosInf (ha : α ∈ Set.Ioo (0 : ℝ) 1)
    (hr : 0 < r) (hk : k + 1 = 2 * r) :
    steklovEig k (symArcs α (k + 1)) ≤ (r : ℝ) * oddCosInf α :=
  steklovEig_upper_of_trials
    (symmetric_upper_trials (orthogonalTrials_of_oddCosInf ha hr hk le_rfl))

end SteklovOdd
