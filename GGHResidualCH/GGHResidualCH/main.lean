import GGHResidualCH.Spine.Physical
import GGHResidualCH.Spine.Obstruction

/-!
# GGH_RESIDUAL_CH, BX01–BX18
The graph theorem, the calibrated regularity theorem and the joint statement
are separate declarations. No theorem assumes CH in order to prove CH.
-/
noncomputable section
namespace GGHResidualCH
open Set RiemannWetzel
set_option autoImplicit false

variable {W Z S : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- G00 for a graph admitting one nonzero smooth profile direction. -/
theorem ch_iff_ggh_residual_wetzel (G : Graph W Z) {smooth : (ℝ → W) → Prop}
    {h : W} (hd : G.D h ≠ 0) (hs : SmoothProfile smooth h) :
    CH ↔ GGH_RESIDUAL_WETZEL G smooth :=
  bx08 hd (G.contains hs)

theorem rw_iff_ggh_residual_wetzel (G : Graph W Z) {smooth : (ℝ → W) → Prop}
    {h : W} (hd : G.D h ≠ 0) (hs : SmoothProfile smooth h) :
    RIEMANN_WETZEL_HYPOTHESIS ↔ GGH_RESIDUAL_WETZEL G smooth :=
  ch_iff_riemann_wetzel_unconditional.symm.trans (ch_iff_ggh_residual_wetzel G hd hs)

/-- A second proof through the elementary interpolation branch. -/
theorem ch_iff_ggh_elementary (G : Graph W Z) {smooth : (ℝ → W) → Prop}
    {h : W} (hd : G.D h ≠ 0) (hs : SmoothProfile smooth h) :
    CH ↔ GGH_RESIDUAL_WETZEL G smooth :=
  bx09_independent hd (G.contains hs)

/-- Every nonzero direction works for a graph on abstract analytic curves. -/
theorem ch_iff_analytic_graph (G : Graph W Z) {h : W} (hd : G.D h ≠ 0) :
    CH ↔ GGH_RESIDUAL_WETZEL G (fun u => AnalyticOnNhd ℝ u unitTimes) := by
  apply ch_iff_ggh_residual_wetzel G hd
  intro c _ f hf t _
  exact (amp_analytic c hf t (mem_univ t)).smul (analyticAt_const (v := h))

/-- The non-vacuous deterministic test does not need CH.
No observation-countability is imposed in this lemma. -/
theorem accumulating_without_ch (G : Graph W Z) {smooth : (ℝ → W) → Prop}
    {h : W} (hd : G.D h ≠ 0) (hs : SmoothProfile smooth h) :
    Window.Accum budget {r | G.realized smooth r ∧ 0 < budget r} := by
  have he : Cardinal.mk (∅ : Set ℝ) ≤ Cardinal.aleph 1 := by simp
  have hw := bx05_transfer hd (G.contains hs) (bx04_source ∅ he)
  intro ε hε
  obtain ⟨Γ, hΓ, hf, hb⟩ := hw ε hε
  have hn : Γ.Nonempty := nonempty_iff_ne_empty.mpr fun e => hΓ (by rw [e]; exact countable_empty)
  obtain ⟨r, hr⟩ := hn
  exact ⟨r, ⟨hf.realizes r hr, hf.positive r hr⟩, hb r hr⟩

/-- BX16. This implication does not require either direction of G00. -/
theorem regular_of_not_res (P : Window.Model S (ℝ → Z) budget)
    {Γ : Set (ℝ → Z)} (ha : Window.Accum budget Γ)
    {a : S} (ha' : a ∉ Window.Res P Γ) : Window.Regular P a := by
  have h : a ∈ (Window.Res P Γ)ᶜ := ha'
  rw [Window.bx16 P ha] at h
  exact h

/-- BX18. No witness can be chosen vacuously under failure of CH. -/
theorem ch_and_regular_iff (G : Graph W Z) {smooth : (ℝ → W) → Prop}
    {h : W} (hd : G.D h ≠ 0) (hs : SmoothProfile smooth h)
    (P : Window.Model S (ℝ → Z) budget) (a : S) :
    CH ∧ Window.Regular P a ↔
      ∃ Γ : Set (ℝ → Z), Coherent (G.realized smooth) Γ ∧ Window.BoundedTails P Γ a := by
  constructor
  · rintro ⟨hc, hr⟩
    obtain ⟨Γ, hw⟩ := (ch_iff_coherent hd (G.contains hs)).mp hc
    exact ⟨Γ, hw, (Window.bx18 P hw.2 a).mp hr⟩
  · rintro ⟨Γ, hw, hb⟩
    exact ⟨hw.ch, (Window.bx18 P hw.2 a).mpr hb⟩

/-- The family can be fixed before the initial datum is chosen. -/
theorem one_family_for_all_data (G : Graph W Z) {smooth : (ℝ → W) → Prop}
    {h : W} (hd : G.D h ≠ 0) (hs : SmoothProfile smooth h)
    (P : Window.Model S (ℝ → Z) budget) :
    CH ↔ ∃ Γ : Set (ℝ → Z), Coherent (G.realized smooth) Γ ∧
      (Window.Res P Γ)ᶜ = {a | Window.Regular P a} ∧
      ∀ a, Window.Regular P a ↔ Window.BoundedTails P Γ a := by
  constructor
  · intro hc
    obtain ⟨Γ, hw⟩ := (ch_iff_coherent hd (G.contains hs)).mp hc
    exact ⟨Γ, hw, Window.bx16 P (Window.tails_accum hw.2), Window.bx18 P hw.2⟩
  · rintro ⟨Γ, hw, _⟩
    exact hw.ch

end GGHResidualCH
end
