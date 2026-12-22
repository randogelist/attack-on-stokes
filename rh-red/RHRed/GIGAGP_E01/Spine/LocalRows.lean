import New.Endgame.ShortAndEnough

/-!
GIGA_GP E01 · LocalRows
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
One prime and one twist. Transfer the gauge before applying the projection.
-/

set_option autoImplicit true

section
open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm
variable {P} (D : Data P)

/-- Only the floor and ceiling signs enter the scalar comparison. -/
private lemma gp_scale_norm {l : ℕ} [Fact l.Prime] [ι : PadicPlace l]
    {q : ℚ} {A G : ℝ} (v : ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^ (⌊A - G⌋ : ℤ)) :
    ‖ιₚ (q : ℂ)‖ = ‖ιₚ ((l : ℂ) ^ (-⌈G - A⌉ : ℤ))‖ := by
  simp [v, ← Int.floor_neg, neg_sub]

open Space PolyRep in
/-- Transport the integral gauge on an abstract algebraic form before
specializing to either lift. Equality of scalar norms suffices. -/
private lemma gp_gauge_transfer {E n : Type} [Field E] [CMType E] [Fintype n]
    {κ e} {l : ℕ} [Fact l.Prime] [ι : PadicPlace l] {a b : ℂ}
    {f f' : AlgForm (E := E) n κ e} (h : ‖ιₚ a‖ = ‖ιₚ b‖)
    (eq : f = f') (hf : b • f' ∈ integralFormsAt ⊤ 1) :
    ∀ g : Gf E n, weylGauge κ e g (a • f.1 g) ≤ 1 := by
  subst f'
  intro g
  have hg := hf.2 g
  change weylGauge κ e (g * 1) (b • f.1 g) ≤ 1 at hg
  rw [mul_one, weylGauge_smul] at hg
  rw [weylGauge_smul, h]
  exact hg

/-- The projected translate preserves integrality. The scalar is arbitrary here. -/
private lemma Data.gp_project_integral {l : ℕ} [Fact l.Prime] [ι : PadicPlace l]
    (ϑ : D.MFoldTwist) (a : ℂ) (s : D.G) (φ : D.ramifiedColumns)
    (h : a • Data.iotaAtLevel (D := D) ϑ (D.poincare (D.scaledInclusion φ)) ∈
      integralForms ι) :
    D.Θ ϑ ((a • D.projectedPoincare) s φ) ∈ integralForms ι := by
  change D.Θ ϑ (a • D.projectedPoincare s φ) ∈ integralForms ι
  rw [map_smul]
  exact goodProjTranslate_mem_integralForms (D := D) ι (ϑ := ϑ) (a := a)
    (z := D.poincare (D.scaledInclusion φ)) h s

/-- Single-prime passage through the seesaw for a fixed twist. -/
lemma Data.gp_lattice_at {q : ℚ} {l : ℕ} [Fact l.Prime] [ι : PadicPlace l]
    (ϑ : D.MFoldTwist) (c : l.Coprime ϑ.levelNorm)
    (v : ‖(q : ℂ_[l])‖ = ‖(l : ℂ_[l])‖ ^
      (⌊D.allowedLoss l - ite (l ∈ D.nonsplitPrimes) (D.gain l) 0⌋ : ℤ)) :
    ∃ r : ℕ, r ≤ ⌊D.allowedLoss l * finrank ℂ D.Column⌋₊ ∧
      ∃ N : Submodule embValRing D.Column,
        IndexDvd D.integralColumns N ((l : embValRing) ^ r) ∧
        ∀ s (φ : D.ramifiedColumns), φ.1 ∈ N →
          D.Θ ϑ (((q : ℂ) • D.projectedPoincare) s φ) ∈ integralForms ι := by
  have hq := gp_scale_norm (l := l) (ι := ι) (q := q) (A := D.allowedLoss l)
    (G := ite (l ∈ D.nonsplitPrimes) (D.gain l) 0) v
  obtain ⟨Ψ, G, S⟩ := D.seesaw.choose_spec ϑ
  obtain ⟨r, hr, N, hN, J⟩ := Data.exists_indexDvd_Bmu_divisible (D := D) (p := l)
    (Int.ceil_lt_add_one (ite (l ∈ D.nonsplitPrimes) (D.gain l) 0 - D.allowedLoss l))
  refine ⟨r, Nat.le_floor hr, N, hN, ?_⟩
  intro s φ hφ
  have hg := gp_gauge_transfer (l := l) (ι := ι) hq (S φ) (J _ _ G c φ.1 hφ φ.2)
  exact D.gp_project_integral (l := l) (ι := ι) ϑ (q : ℂ) s φ hg
end
