import GGHResidualPhysical.Spine.Prefix

noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

/-- BX09. A first unit contact, including a contact at the right endpoint. -/
theorem contact_below {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 < 1)
    {t : ℝ} (ht : 0 < t) (h : ¬ ∀ x ∈ Icc 0 t, f x ≤ 1) :
    ∃ s ∈ Ioc 0 t, f s = 1 ∧ ∀ x ∈ Icc 0 s, f x ≤ 1 := by
  push Not at h
  obtain ⟨x, hx, hfx⟩ := h
  let A := Icc 0 t ∩ f ⁻¹' ({1} : Set ℝ)
  have hc : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨y, hy, he⟩ := intermediate_value_Icc hx.1 hf.continuousOn
    (show (1:ℝ) ∈ Icc (f 0) (f x) from ⟨h0.le, hfx.le⟩)
  obtain ⟨s, hs⟩ := hc.exists_isLeast ⟨y, ⟨hy.1, hy.2.trans hx.2⟩, he⟩
  have e : f s = 1 := hs.1.2
  have hpos : 0 < s := lt_of_le_of_ne hs.1.1.1 (by intro h'; rw [← h'] at e; exact h0.ne e)
  refine ⟨s, ⟨hpos, hs.1.1.2⟩, e, ?_⟩
  intro z hz
  by_contra! hgt
  obtain ⟨u, hu, heu⟩ := intermediate_value_Icc hz.1 hf.continuousOn
    (show (1:ℝ) ∈ Icc (f 0) (f z) from ⟨h0.le, hgt.le⟩)
  have hsu := hs.2 (show u ∈ A from ⟨⟨hu.1, hu.2.trans (hz.2.trans hs.1.1.2)⟩, heu⟩)
  exact hgt.ne (e.symm.trans (congrArg f (le_antisymm (hsu.trans hu.2) hz.2)))

theorem first_contact {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0)
    {t : ℝ} (ht : 0 < t) (h : ¬ ∀ x ∈ Icc 0 t, f x ≤ 1) :
    ∃ s ∈ Ioc 0 t, f s = 1 ∧ ∀ x ∈ Icc 0 s, f x ≤ 1 :=
  contact_below hf (h0.trans_lt zero_lt_one) ht h

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace Scale
variable {X : Scale S H W Z} {a : S} {n : ℕ} {t s : ℝ}
  {i j : Option (ℝ → Z)} {v w : Trace H}

/-- Local right extension with a step uniform over bounded terminal data.
The left endpoint 0 is covered by the same local operator. -/
def LocalSteps (X : Scale S H W Z) : Prop :=
  ∀ a n i (B : ℝ), ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ horizon n →
    t ≤ s + δ → (s = 0 ∨ ∃ w, X.Lift a n s i w ∧ w.Y s ≤ B) → ∃ w, X.Lift a n t i w

/-- Finite induction avoids a choice of compatible maximal trial paths. -/
theorem reach (L : X.LocalSteps) (a : S) (n : ℕ) (i : Option (ℝ → Z)) (B : ℝ)
    (ht : 0 < t) (hn : t ≤ horizon n)
    (hb : ∀ s, s ≤ t → ∀ w, X.Lift a n s i w → w.Y s ≤ B) :
    ∃ w, X.Lift a n t i w := by
  obtain ⟨δ, hd, step⟩ := L a n i B
  have aux (k : ℕ) : ∀ u : ℝ, 0 < u → u ≤ t → u ≤ k * δ → ∃ w, X.Lift a n u i w := by
    induction k with
    | zero =>
      intro u hu _ h
      simp only [Nat.cast_zero, zero_mul] at h
      exact (hu.not_ge h).elim
    | succ k ih =>
      intro u hu hut hk
      rw [Nat.cast_succ, add_mul, one_mul] at hk
      by_cases h : u ≤ δ
      · exact step 0 u le_rfl hu (hut.trans hn) (by linarith) (Or.inl rfl)
      · have hp : 0 < u - δ := by linarith
        have hs : u - δ ≤ t := by linarith
        obtain ⟨w, hw⟩ := ih (u - δ) hp hs (by linarith)
        exact step (u - δ) u hp.le (by linarith) (hut.trans hn) (by linarith)
          (Or.inr ⟨w, hw, hb _ hs _ hw⟩)
  obtain ⟨k, hk⟩ := exists_nat_gt (t / δ)
  exact aux k t ht le_rfl ((div_lt_iff₀ hd).mp hk).le

def Stop (X : Scale S H W Z) (a : S) (n : ℕ) (t : ℝ) (j : Option (ℝ → Z))
    (v w : Trace H) : Prop :=
  0 < t ∧ t ≤ horizon n ∧ v.b = t ∧ w.b ≤ t ∧ X.Lift a n w.b j w ∧
  (∀ x ∈ Icc 0 w.b, v.gap w x ≤ 1) ∧ (w.b = t ∨ v.gap w w.b = 1)

theorem stopped_trial (L : X.LocalSteps) (hv : X.Lift a n t i v) (j : Option (ℝ → Z)) :
    ∃ w, X.Stop a n t j v w := by
  by_contra hn
  have small (s : ℝ) (hs : s ≤ t) (w : Trace H) (hw : X.Lift a n s j w) :
      ∀ x ∈ Icc 0 s, v.gap w x ≤ 1 := by
    by_contra hh
    have hz : v.gap w 0 = 0 := by simp [Trace.gap, hw.initial, hv.initial]
    obtain ⟨b, hb, he, hlo⟩ := first_contact (v.contGap w) hz hw.1 hh
    apply hn
    refine ⟨w.cut hb.1, hv.1, hv.2.1, hv.tag, hb.2.trans hs, hw.cut hb.1 hb.2, ?_, Or.inr ?_⟩
    · intro x hx
      unfold Trace.gap
      rw [w.cut_eq hb.1 hx]
      exact hlo x hx
    · change ‖(w.cut hb.1).u b - v.u b‖ ^ 2 = 1
      rw [w.cut_eq hb.1 (right_mem_Icc.mpr hb.1.le)]
      exact he
  have bound (s : ℝ) (hs : s ≤ t) (w : Trace H) (hw : X.Lift a n s j w) :
      w.Y s ≤ 2 * v.peak + 2 := by
    have hy := v.y_le (show s ∈ Icc 0 v.b from ⟨hw.1.le, hs.trans hv.tag.ge⟩)
    exact (v.close_bound w s (small s hs w hw s ⟨hw.1.le, le_rfl⟩)).trans
      (by linarith only [hy])
  obtain ⟨w, hw⟩ := reach L a n j _ hv.1 hv.2.1 bound
  apply hn
  refine ⟨w, hv.1, hv.2.1, hv.tag, hw.tag.le, ?_, ?_, Or.inl hw.tag⟩
  · rw [hw.tag]; exact hw
  · rw [hw.tag]; exact small t le_rfl w hw

theorem first_exit (h : X.Stop a n t j v w) (hf : ¬ X.Lift a n t j w) :
    1 ≤ v.err w := by
  obtain ⟨_, _, hv, hb, hw, _, e | e⟩ := h
  · exact (hf (by rw [← e]; exact hw)).elim
  · rw [← e]
    exact v.gap_le w ⟨w.pos.le, le_min (hb.trans hv.ge) le_rfl⟩

end Scale
end GGHResidualPhysical
end
