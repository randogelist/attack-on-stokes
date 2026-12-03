import MethbokeAddon.WeakFouriermanB.WeakFouriermanB

/-!
# The native periodic maximal endpoint and physical action

Work on the same strong front and use its physical dissipation, including
the period-one derivative factor. No approximation or finiteness hypothesis
is imposed on the front. The global predicate has the datumwise NSE-B type.
-/

set_option autoImplicit false

open Set Filter MeasureTheory SingularClosure QuasiFeffermanB
open MethbokeAddon.WeakFouriermanB
open scoped ContDiff ENNReal

namespace AttackOnStokes.XRegular
noncomputable section

/-- Ordinary global periodic regularity for one datum. -/
def Regular3 (ν : ℝ) (a : Field) : Prop :=
  ∃ (U : Velocity) (P : Pressure), GlobalSmoothNSE ν a U P

theorem regular3_iff_lifetime_top (ν : ℝ) (hν : 0 < ν)
    (a : Field) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a u p τ) :
    Regular3 ν a ↔ τ = ⊤ := by
  constructor
  · rintro ⟨U, P, hglobal⟩
    by_contra hfinite
    have hlarge : 0 < τ.toReal + 1 := by positivity
    have hbound : ENNReal.ofReal (τ.toReal + 1) ≤ τ :=
      F.no_extension (τ.toReal + 1) U P hlarge
        (global_smooth_to_initial_front ν (τ.toReal + 1) a U P hglobal)
    have hstrict : τ < ENNReal.ofReal (τ.toReal + 1) := by
      calc
        τ = ENNReal.ofReal τ.toReal := (ENNReal.ofReal_toReal hfinite).symm
        _ < ENNReal.ofReal (τ.toReal + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr
            (by linarith)
    exact (not_lt_of_ge hbound) hstrict
  · intro ht
    have hcut : ENNReal.ofReal (QuasiFeffermanB.cutoff (criticalL2Representative a) ν) < τ := by
      rw [ht]
      exact ENNReal.ofReal_lt_top
    obtain ⟨_, U, P, hglobal, _⟩ :=
      maximal_classical_front_global_of_strict_cutoff ν a u p τ hν F hcut
    exact ⟨U, P, hglobal⟩

/-- The physical square-gradient action diverges on the half-open maximal
interval at any finite endpoint. No terminal slice is used. -/
theorem terminal_action (ν : ℝ) (hν : 0 < ν)
    (a : Field) (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a u p τ) (hτ : τ < ⊤) :
    (∫⁻ t in Ico (0 : ℝ) τ.toReal, (ENNReal.ofReal (physicalDissipation (u t))) ^ 2) = ⊤ := by
  by_contra hne
  have hfinite : τ ≠ ⊤ := hτ.ne
  have hT : 0 < τ.toReal := ENNReal.toReal_pos F.lifetime_pos.ne' hfinite
  have H := maximal_classical_front_restrict_le ν τ.toReal a u p τ F hT
    (ENNReal.ofReal_toReal hfinite).le
  have hu : ContDiffOn ℝ ∞ (fun z : ℝ × Vec => u z.1 z.2)
      (localFrontSpacetime τ.toReal) :=
    H.velocity_smooth.mono (fun z hz => ⟨hz.1.le, hz.2⟩)
  have hm := local_physicalDissipation_aestronglyMeasurable u τ.toReal hu
  have hsub : Ioo (0 : ℝ) τ.toReal ⊆ Ico (0 : ℝ) τ.toReal :=
    fun _ ht => ⟨ht.1.le, ht.2⟩
  have hopen :
      (∫⁻ t in Ioo (0 : ℝ) τ.toReal, (ENNReal.ofReal (physicalDissipation (u t))) ^ 2) < ⊤ :=
    (lintegral_mono_set hsub).trans_lt (lt_top_iff_ne_top.mpr hne)
  have hD : Integrable (fun t => physicalDissipation (u t) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) τ.toReal)) := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hm.pow 2)
      (Eventually.of_forall fun t => sq_nonneg (physicalDissipation (u t)))).mp
    change (∫⁻ t in Ioo (0 : ℝ) τ.toReal, ENNReal.ofReal (physicalDissipation (u t) ^ 2)) ≠ ⊤
    have heq :
        (∫⁻ t in Ioo (0 : ℝ) τ.toReal, ENNReal.ofReal (physicalDissipation (u t) ^ 2)) =
        (∫⁻ t in Ioo (0 : ℝ) τ.toReal, (ENNReal.ofReal (physicalDissipation (u t))) ^ 2) := by
      apply lintegral_congr_ae
      filter_upwards with t
      have hnonneg : 0 ≤ physicalDissipation (u t) :=
        integral_nonneg (gradientSquareDensity_nonneg (u t))
      exact ENNReal.ofReal_pow hnonneg 2
    rw [heq]
    exact hopen.ne
  obtain ⟨R, _, hb⟩ := initial_front_uniform_H1_of_dissipation_square
    ν τ.toReal a u p hν hT H hD
  apply hfinite
  apply maximal_classical_lifetime_eq_top_of_uniform_H1 ν R a u p τ hν F
  intro t ht htτ
  exact hb t ⟨ht, (ENNReal.ofReal_lt_iff_lt_toReal ht hfinite).mp htτ⟩

end
end AttackOnStokes.XRegular
