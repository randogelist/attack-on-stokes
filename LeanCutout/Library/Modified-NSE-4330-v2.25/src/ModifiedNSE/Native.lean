import NSEABReduction

/-!
Ordinary Fourier charge of the actual three-dimensional maximal classical
trajectory. All windows include their right endpoint when the trajectory
exists there. Only preterminal times are sampled. This permits a window
ending at a finite maximal lifetime to detect divergence.
-/

set_option autoImplicit false

open Set SingularClosure QuasiFeffermanB MethbokeAddon.WeakFouriermanB
open scoped ENNReal

namespace ModifiedNSE.Native
noncomputable section

/-- The full square-gradient charge in the period-one Fourier convention.
On smooth slices the series is summable and physical Parseval applies. -/
def sliceFourierCharge (v : Field) : ℝ :=
  (4 * Real.pi ^ 2) * FourierEnstrophy (datumFourierCoeff v)

theorem sliceFourierCharge_eq_dissipation (v : Field) (hv : SmoothSigmaZero v) :
    sliceFourierCharge v = physicalDissipation v :=
  (smoothSigmaZero_dissipation_eq_fourierEnstrophy v hv).symm

/-- A single real bound controls every available slice in the closed window. -/
def FrontFourierBound (u : Velocity) (τ : ℝ≥0∞) (H : ℝ) : Prop :=
  ∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) H, ENNReal.ofReal t < τ → sliceFourierCharge (u t) ≤ B

/-- The ordinary Fourier peak is bounded precisely on windows ending strictly
before the maximal lifetime. -/
theorem frontFourierBound_iff (ν : ℝ) (hν : 0 < ν) (a : Field)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a u p τ) (H : ℝ) (hH : 0 ≤ H) :
    FrontFourierBound u τ H ↔ ENNReal.ofReal H < τ := by
  constructor
  · rintro ⟨B, hB⟩
    by_contra hnot
    have hle : τ ≤ ENNReal.ofReal H := le_of_not_gt hnot
    have htop : τ = ⊤ := by
      apply maximal_classical_lifetime_eq_top_of_uniform_H1 ν (2 * B) a u p τ hν F
      intro t ht htτ
      have htH : t < H :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp (htτ.trans_le hle)
      obtain ⟨S, _, htS, hSτ⟩ := ENNReal.lt_iff_exists_real_btwn.mp htτ
      have htS' : t < S := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp htS
      have hs := initial_front_smooth_slices ν S a u p
        (F.finite_front S (ht.trans_lt htS') hSτ) t ⟨ht, htS'⟩
      have hd := hB t ⟨ht, htH.le⟩ htτ
      rw [sliceFourierCharge_eq_dissipation (u t) hs] at hd
      have he := smooth_periodic_meanZero_energy_le_dissipation (u t)
        hs.smooth hs.periodic hs.mean_zero
      unfold physicalH1Square
      linarith
    rw [htop] at hle
    exact (not_le_of_gt ENNReal.ofReal_lt_top) hle
  · intro hlt
    obtain ⟨S, _, hHS, hSτ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlt
    have hHS' : H < S := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hH).mp hHS
    have FS := F.finite_front S (hH.trans_lt hHS') hSτ
    have hc := initial_physicalDissipation_continuousOn_Icc u S FS.velocity_smooth H hHS'
    obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) H)).bddAbove_image hc
    refine ⟨B, ?_⟩
    intro t ht _
    have hs := initial_front_smooth_slices ν S a u p FS t ⟨ht.1, ht.2.trans_lt hHS'⟩
    rw [sliceFourierCharge_eq_dissipation (u t) hs]
    exact hB ⟨t, ht, rfl⟩

/-- Literal datumwise periodic regularity from the NSE-B contract. -/
def Regular3 (ν : ℝ) (a : Field) : Prop :=
  ∃ (U : Velocity) (P : Pressure), GlobalSmoothNSE ν a U P

private theorem regular3_iff_strictCutoff (ν : ℝ) (hν : 0 < ν) (a : Field)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a u p τ) :
    Regular3 ν a ↔ ENNReal.ofReal (cutoff (criticalL2Representative a) ν) < τ := by
  let H := cutoff (criticalL2Representative a) ν
  have hH : 0 ≤ H := CUTOFF_NONNEG (criticalL2Representative a) hν
  constructor
  · rintro ⟨U, P, hg⟩
    have hlt : H < H + 1 := by linarith
    have hle := F.no_extension (H + 1) U P (hH.trans_lt hlt)
      (global_smooth_to_initial_front ν (H + 1) a U P hg)
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hH).mpr hlt).trans_le hle
  · intro hlt
    obtain ⟨_, U, P, hg, _⟩ :=
      maximal_classical_front_global_of_strict_cutoff ν a u p τ hν F hlt
    exact ⟨U, P, hg⟩

theorem regular3_iff_lifetime_top (ν : ℝ) (hν : 0 < ν) (a : Field)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a u p τ) :
    Regular3 ν a ↔ τ = ⊤ := by
  have hcut := regular3_iff_strictCutoff ν hν a u p τ F
  constructor
  · intro hreg
    exact (maximal_classical_front_global_of_strict_cutoff ν a u p τ hν F
      (hcut.mp hreg)).1
  · intro ht
    apply hcut.mpr
    rw [ht]
    exact ENNReal.ofReal_lt_top

/-- Only the single finite, datum-dependent QFB window is needed in 3D. -/
theorem regular3_iff_frontFourierBound (ν : ℝ) (hν : 0 < ν) (a : Field)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a u p τ) :
    Regular3 ν a ↔ FrontFourierBound u τ (cutoff (criticalL2Representative a) ν) :=
  (regular3_iff_strictCutoff ν hν a u p τ F).trans
    (frontFourierBound_iff ν hν a u p τ F (cutoff (criticalL2Representative a) ν)
      (CUTOFF_NONNEG (criticalL2Representative a) hν)).symm

/-- Failure of datumwise global regularity produces arbitrarily large actual
Fourier charge before the maximal endpoint and by the physical cutoff. -/
theorem not_regular3_iff_charge_exceeds (ν : ℝ) (hν : 0 < ν) (a : Field)
    (u : Velocity) (p : Pressure) (τ : ℝ≥0∞)
    (F : MaximalClassicalFront ν a u p τ) :
    ¬ Regular3 ν a ↔ ∀ B : ℝ, ∃ t ∈ Icc (0 : ℝ) (cutoff (criticalL2Representative a) ν),
      ENNReal.ofReal t < τ ∧ B < sliceFourierCharge (u t) := by
  have hreg := regular3_iff_frontFourierBound ν hν a u p τ F
  constructor
  · intro hn B
    by_contra hnone
    apply hn
    apply hreg.mpr
    refine ⟨B, ?_⟩
    intro t ht htτ
    by_contra hover
    exact hnone ⟨t, ht, htτ, lt_of_not_ge hover⟩
  · intro h hg
    obtain ⟨B, hB⟩ := hreg.mp hg
    obtain ⟨t, ht, htτ, hlt⟩ := h B
    exact (not_lt_of_ge (hB t ht htτ)) hlt

/-- The observable concerns a genuine maximal front for this datum and viscosity. -/
def PeriodicFourierFinite (ν : ℝ) (a : Field) : Prop :=
  ∃ (τ : ℝ≥0∞) (u : Velocity) (p : Pressure), MaximalClassicalFront ν a u p τ ∧
    FrontFourierBound u τ (cutoff (criticalL2Representative a) ν)

theorem regular3_iff_periodicFourierFinite (ν : ℝ) (hν : 0 < ν) (a : Field)
    (ha : SmoothSigmaZero a) :
    Regular3 ν a ↔ PeriodicFourierFinite ν a := by
  constructor
  · intro hg
    obtain ⟨τ, u, p, F⟩ := smooth_datum_maximal_classical_front_exists ν hν a ha
    exact ⟨τ, u, p, F, (regular3_iff_frontFourierBound ν hν a u p τ F).mp hg⟩
  · rintro ⟨τ, u, p, F, hpeak⟩
    exact (regular3_iff_frontFourierBound ν hν a u p τ F).mpr hpeak

def PeriodicFourierCoverage (ν : ℝ) : Prop :=
  ∀ a : Field, SmoothSigmaZero a → PeriodicFourierFinite ν a

theorem nseB_iff_periodicFourierCoverage (ν : ℝ) (hν : 0 < ν) :
    MethbokeAddon.EhrenfestObstruction.NSE_B ν ↔ PeriodicFourierCoverage ν := by
  constructor
  · intro hg a ha
    exact (regular3_iff_periodicFourierFinite ν hν a ha).mp (hg a ha)
  · intro hpeak a ha
    exact (regular3_iff_periodicFourierFinite ν hν a ha).mpr (hpeak a ha)

open MethbokeAddon.NSEABReduction

/-- Exactly the transfer still needed to read the periodic observable as NSE-A. -/
theorem nseA_iff_coverage_iff_obstructionTransfer (ν : ℝ) (hν : 0 < ν) :
    (MethbokeAddon.R3Ehrenfest.NSE_A ν ↔ PeriodicFourierCoverage ν) ↔
      (WholeSpaceObstruction ν ↔ PeriodicObstruction ν) := by
  have hb := nseB_iff_periodicFourierCoverage ν hν
  have htransfer := equivalence_iff_obstruction_transfer ν hν
  exact ⟨fun h => htransfer.mp (h.trans hb.symm), fun h => (htransfer.mpr h).trans hb⟩

end
end ModifiedNSE.Native
