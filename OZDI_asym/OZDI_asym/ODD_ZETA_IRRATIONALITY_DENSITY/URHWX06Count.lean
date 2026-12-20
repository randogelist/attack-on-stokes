import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrand

/-!
# WX-06. Two persistent roots obstruct the finite count

A single pair in a fixed disk suffices. No localization of every root
in a growing disk is needed in this direction.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter GrandReadout
open scoped Topology

/-- Count with multiplicity. For positive scale the cutoff is |Re w| > 1/d. -/
def rootCount (E : EulerData) (X : ℕ) (R : ℝ) : ℕ :=
  ((E.poly X).roots.filter (fun w => ‖w‖ ≤ R ∧ 1 < scale X * |w.re|)).card

/-- The prescribed moving cutoff of the WX-06 paper. -/
def movingCount (E : EulerData) (X : ℕ) : ℕ :=
  rootCount E X (Real.sqrt (scale X))

/-- The radius can be fixed first. There is no prescribed speed of growth. -/
def WindowTest (E : EulerData) : Prop :=
  ∀ M : ℕ, ∃ᶠ X in atTop, rootCount E X (M : ℝ) ≤ 1

/-- Only one nearby root is required, even for a multiple zero. -/
def Persistent (H : ℂ → ℂ) (E : EulerData) : Prop :=
  ∀ z : ℂ, H z = 0 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in atTop, ∃ w ∈ (E.poly X).roots, ‖w - z‖ < ε

theorem rootCount_mono (E : EulerData) (X : ℕ) : Monotone (rootCount E X) := by
  intro R S h
  unfold rootCount
  apply Multiset.card_le_card
  rw [Multiset.le_filter]
  refine ⟨Multiset.filter_le _ _, ?_⟩
  intro w hw
  simp only [Multiset.mem_filter] at hw
  exact ⟨hw.2.1.trans h, hw.2.2⟩

theorem windowTest_of_growing {E : EulerData} {r : ℕ → ℝ}
    (grow : Tendsto r atTop atTop)
    (test : ∃ᶠ X in atTop, rootCount E X (r X) ≤ 1) : WindowTest E := by
  intro M
  exact (test.and_eventually (grow.eventually (eventually_ge_atTop (M : ℝ)))).mono
    fun X h => (rootCount_mono E X h.2).trans h.1

theorem windowTest_of_moving {E : EulerData}
    (test : ∃ᶠ X in atTop, movingCount E X ≤ 1) : WindowTest E :=
  windowTest_of_growing (E := E) (r := fun X => Real.sqrt (scale X))
    (Real.tendsto_sqrt_atTop.comp scale_grows) test

private theorem two_members {s : Multiset ℂ} {a b : ℂ}
    (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) : 1 < s.card := by
  have hp := Multiset.card_pos_iff_exists_mem.mpr ⟨a, ha⟩
  by_contra hn
  have he : s.card = 1 := by omega
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.mp he
  exact hne ((Multiset.mem_singleton.mp ha).trans (Multiset.mem_singleton.mp hb).symm)

variable {E : EulerData} {H : ℂ → ℂ}

private theorem detected_root (h : Persistent H E) {z : ℂ} (hz : H z = 0)
    (hne : z.re ≠ 0) :
    ∀ᶠ X : ℕ in atTop, ∃ w ∈ (E.poly X).roots,
      ‖w‖ ≤ ‖z‖ + |z.re| / 2 ∧ |w.re - z.re| < |z.re| / 2 ∧
        1 < scale X * |w.re| := by
  have hp := half_pos (abs_pos.mpr hne)
  filter_upwards [h z hz _ hp, scale_grows.eventually
    (eventually_gt_atTop (1 / (|z.re| / 2)))] with X hw hx
  obtain ⟨w, hw, hd⟩ := hw
  have ha : |w.re - z.re| < |z.re| / 2 := (Complex.abs_re_le_norm (w - z)).trans_lt hd
  have hl : |z.re| / 2 ≤ |w.re| := by
    rcases le_total 0 z.re with hpz | hnz
    · rw [abs_of_nonneg hpz] at ha ⊢
      linarith [(abs_lt.mp ha).1, le_abs_self w.re]
    · rw [abs_of_nonpos hnz] at ha ⊢
      linarith [(abs_lt.mp ha).2, neg_le_abs w.re]
  refine ⟨w, hw, ?_, ha, ?_⟩
  · linarith [norm_sub_norm_le w z]
  · exact ((div_lt_iff₀ hp).mp hx).trans_le
      (mul_le_mul_of_nonneg_left hl (scale_nonneg X))

/-- A right-hand completion zero forces a pair inside one fixed disk. -/
theorem persistent_pair (fe : FunctionalEquation H) (h : Persistent H E)
    {z : ℂ} (hz : H z = 0) (hr : 0 < z.re) :
    ∃ M : ℕ, ∀ᶠ X in atTop, 1 < rootCount E X (M : ℝ) := by
  have hl : (mirror z).re < 0 := neg_lt_zero.mpr hr
  obtain ⟨M, hM⟩ := exists_nat_gt
    (max (‖z‖ + |z.re| / 2) (‖mirror z‖ + |(mirror z).re| / 2))
  refine ⟨M, ?_⟩
  filter_upwards [detected_root h hz hr.ne', detected_root h (fe.reflect hz) hl.ne]
    with X hu hv
  obtain ⟨u, hu, hum, hpos, hus⟩ := hu
  obtain ⟨v, hv, hvm, hneg, hvs⟩ := hv
  have hne : u ≠ v := by
    intro he
    rw [he, abs_of_pos hr] at hpos
    change |v.re - -z.re| < |-z.re| / 2 at hneg
    rw [abs_neg, abs_of_pos hr] at hneg
    linarith [(abs_lt.mp hpos).1, (abs_lt.mp hneg).2]
  unfold rootCount
  refine two_members (a := u) (b := v) ?_ ?_ hne
  · simp only [Multiset.mem_filter]
    exact ⟨hu, hum.trans ((le_max_left _ _).trans hM.le), hus⟩
  · simp only [Multiset.mem_filter]
    exact ⟨hv, hvm.trans ((le_max_right _ _).trans hM.le), hvs⟩

theorem axis_of_windowTest (fe : FunctionalEquation H) (h : Persistent H E)
    (test : WindowTest E) : ∀ z, H z = 0 → z.re = 0 := by
  have no (z : ℂ) (hz : H z = 0) (hr : 0 < z.re) : False := by
    obtain ⟨M, hm⟩ := persistent_pair fe h hz hr
    obtain ⟨_, hu, hl⟩ := ((test M).and_eventually hm).exists
    exact hu.not_gt hl
  intro z hz
  exact le_antisymm (le_of_not_gt (no z hz))
    (le_of_not_gt fun hl => no (mirror z) (fe.reflect hz) (neg_pos.mpr hl))

/-- The sufficient direction only needs the forward reading of marks. -/
theorem line_of_windowTest {Z : ℂ → Prop} (fe : FunctionalEquation H)
    (read : ∀ s, Z s → H (PoissonLelong.center s) = 0)
    (h : Persistent H E) (test : WindowTest E) :
    ∀ s, Z s → s.re = (1:ℝ)/2 := by
  intro s hs
  exact sub_eq_zero.mp (show s.re - (1:ℝ)/2 = 0 from
    axis_of_windowTest fe h test _ (read s hs))

end Secondgen.Admission.OddURH.WX06

end
