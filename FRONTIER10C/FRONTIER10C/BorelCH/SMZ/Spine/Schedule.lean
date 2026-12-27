import FRONTIER10C.BorelCH.SMZ.Spine.Statements

namespace FRONTIER10C.BorelCH.SMZ

set_option autoImplicit false

/-- Under CH, order all real sequences so that the predecessors of each
sequence, including the sequence itself, form a countable set. -/
theorem schedule_of_ch (h : CH) :
    ∃ R : (ℕ → ℝ) → (ℕ → ℝ) → Prop,
      (∀ s t, R s t ∨ R t s) ∧ ∀ t, {s | R s t}.Countable := by
  have hsize : Cardinal.mk (ℕ → ℝ) = Cardinal.aleph 1 := by
    calc
      _ = Cardinal.mk ℝ ^ Cardinal.mk ℕ := (Cardinal.power_def ℝ ℕ).symm
      _ = Cardinal.mk ℝ := by
        rw [Cardinal.mk_real, Cardinal.mk_nat, Cardinal.continuum_power_aleph0]
      _ = Cardinal.aleph 1 := h
  obtain ⟨r, hr, htype⟩ := Cardinal.exists_ord_eq (ℕ → ℝ)
  let _ : IsWellOrder (ℕ → ℝ) r := hr
  refine ⟨fun s t => Ordinal.typein r s ≤ Ordinal.typein r t,
    fun s t => le_total (Ordinal.typein r s) (Ordinal.typein r t), ?_⟩
  intro t
  have hlt := Cardinal.card_typein_lt (r := r) t htype
  rw [Ordinal.card_typein, hsize] at hlt
  have hpred : {s : ℕ → ℝ | r s t}.Countable :=
    Cardinal.le_aleph0_iff_subtype_countable.mp (Cardinal.lt_aleph_one_iff.mp hlt)
  apply (hpred.insert t).mono
  intro s hs
  change Ordinal.typein r s ≤ Ordinal.typein r t at hs
  apply Set.mem_insert_iff.mpr
  rcases lt_or_eq_of_le hs with hst | hst
  · exact Or.inr ((Ordinal.typein_lt_typein r).mp hst)
  · exact Or.inl ((Ordinal.typein_inj r).mp hst)

end FRONTIER10C.BorelCH.SMZ
