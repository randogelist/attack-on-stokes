import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.main
import RiemannHypothesis.Xi.UnconditionalLagariasEquivalence
import RiemannHypothesis.Xi.RiemannHypothesisBridge

/-!
A primitive zero from the existing xi divisor. The strip comparison uses
only its real part. No Hardy witness is supplied by the caller.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O04

open LanglandsAssembly TheEndOfRH Infrastructure SplitPNT

section Xi

open OverflowResidueRH

theorem xi_zero : ∃ w : ℂ, entireRiemannXi w = 0 := by
  have hex : ∃ z : ℂ, EntireXiPullback z = 0 := by
    rcases entireXiPullbackCanonicalHadamardLogDerivativeDataUnconditional.support_nonempty with
      hm | hi
    · exact ⟨0, entireXiPullbackOriginMultiplicity_ne_zero_iff.mp hm⟩
    · exact ⟨_, entireXiPullbackZeroOccurrenceLoc_is_zero (Classical.choice hi)⟩
  obtain ⟨z, hz⟩ := hex
  exact ⟨(1 / 2 : ℂ) + Complex.I * z, hz⟩

theorem zeta_zero_in_strip :
    ∃ w : ℂ, InCriticalStrip w ∧ riemannZeta w = 0 := by
  obtain ⟨w, hw⟩ := xi_zero
  exact ⟨w, entireRiemannXi_zero_re_mem_Ioo hw,
    riemannZeta_eq_zero_of_entireRiemannXi_zero hw⟩

end Xi

theorem primitive_zero :
    ∃ (d : PrimitiveDirichletFactor) (w : ℂ), InCriticalStrip w ∧ d.value w = 0 := by
  obtain ⟨w, hw, hz⟩ := zeta_zero_in_strip
  obtain ⟨d, _, hd⟩ := WX01.conductor_model (1 : DirichletCharacter ℂ 1)
  refine ⟨d, w, hw, (hd.zero_iff hw).mp ?_⟩
  rw [DirichletCharacter.LFunction_modOne_eq]
  exact hz

theorem primitive_line_point :
    ∃ (d : PrimitiveDirichletFactor) (w : ℂ), d.value w = 0 ∧ w.re = (1 : ℝ) / 2 := by
  obtain ⟨d, w, hs, hz⟩ := primitive_zero
  exact ⟨d, w, hz, literal_dirichlet_line d w ⟨hs, hz⟩⟩

/-- This uses the actual quantifiers of OutsideTwists. An equal real
part suffices, even if the imaginary parts differ. -/
theorem outside_iff_off_line (f : ℂ → ℂ) :
    WX01.OutsideTwists f ↔
      ∃ s : ℂ, InCriticalStrip s ∧ f s = 0 ∧ s.re ≠ (1 : ℝ) / 2 := by
  constructor
  · rintro ⟨s, hs, hz, miss⟩
    obtain ⟨d, w, hw, he⟩ := primitive_line_point
    exact ⟨s, hs, hz, fun h => miss d w hw (he.trans h.symm)⟩
  · rintro ⟨s, hs, hz, off⟩
    refine ⟨s, hs, hz, ?_⟩
    intro d w hw he
    have strip : InCriticalStrip w := by
      rw [InCriticalStrip, he]
      exact hs
    exact off (he.symm.trans (literal_dirichlet_line d w ⟨strip, hw⟩))

variable {H : StripLFamily} {G : LanglandsFamily}

theorem line_iff_no_outside (H : StripLFamily) :
    H.RH ↔ ∀ L, ¬ WX01.OutsideTwists (H.value L) := by
  constructor
  · intro line L outside
    obtain ⟨s, hs, hz, off⟩ := (outside_iff_off_line _).mp outside
    exact off (line L s ⟨hs, hz⟩)
  · intro h L s hs
    change InCriticalStrip s ∧ H.value L s = 0 at hs
    by_contra off
    exact h L ((outside_iff_off_line _).mpr ⟨s, hs.1, hs.2, off⟩)

theorem residual_of_line (line : H.RH) : Residual H G := by
  intro L outside
  exact ((line_iff_no_outside H).mp line L outside).elim

theorem sector_of_line (line : H.RH) : Sector H G :=
  Or.inr (Or.inl (residual_of_line line))

theorem residual_iff_line (hg : GRAND_RH G) :
    Residual H G ↔ H.RH :=
  ⟨strip_line hg, fun line => residual_of_line line⟩

/-- The converse uses the two separate inputs for the Grand and
Dedekind branches. The forward construction above is independent of them. -/
theorem sector_iff_line (hg : GRAND_RH G)
    (hd : REPRESENTED_DEDEKIND_RH literalDedekindFamily) :
    Sector H G ↔ H.RH :=
  ⟨fun h => sector_of_literal h hg hd, fun line => sector_of_line line⟩

theorem sector_iff_line_on_tower {T : Tower} (data : TowerBackground T)
    (prime : CX_PNT_SPLIT_FOURTH T) (g : GrandData G) :
    Sector H G ↔ H.RH :=
  sector_iff_line g.line (literal_of_fourth data prime)

end Secondgen.Admission.OddURH.O04

end
