import ModifiedNSE.AllDimensions

/-! A one-window viscosity union for solenoidal Schwartz fields on Euclidean space. -/

set_option autoImplicit false

namespace ModifiedNSE.Euclidean
noncomputable section

open scoped ENNReal NNReal

variable {d : ℕ}

/-- A positive classical lifetime already bounds every initial Fourier moment. -/
theorem Evolution.initialMoment_lt_top {ν : ℝ} {a : Datum d} {u : Velocity d}
    {p : Pressure d} {τ : ℝ≥0∞} (e : Evolution ν a u p τ) (m : ℕ) :
    fieldMoment m a.value < ⊤ := by
  have hbefore : ENNReal.ofReal (0 : ℝ) < τ := by
    simpa only [ENNReal.ofReal_zero] using e.positive
  obtain ⟨K, hK, hb⟩ := e.sobolev_windows m 0 le_rfl hbefore
  rw [← e.initial]
  exact (hb 0 ⟨le_rfl, le_rfl⟩).trans_lt hK

/-- With critical threshold ε*ν this choice has a margin of one in norm. -/
def admissionViscosity (ε : ℝ) (a : Datum d) : ℝ :=
  (1 + Real.sqrt (fieldMoment (d - 2) a.value).toReal) / ε

theorem admissionViscosity_pos {ε : ℝ} (hε : 0 < ε) (a : Datum d) :
    0 < admissionViscosity ε a := by
  unfold admissionViscosity
  exact div_pos (by positivity) hε

private theorem small_at_admissionViscosity {ε : ℝ} (hε : 0 < ε) (a : Datum d)
    (hm : fieldMoment (d - 2) a.value < ⊤) :
    fieldMoment (d - 2) a.value <
      ENNReal.ofReal ((ε * admissionViscosity ε a) ^ 2) := by
  let M := fieldMoment (d - 2) a.value
  have hcancel : ε * admissionViscosity ε a = 1 + Real.sqrt M.toReal :=
    mul_div_cancel₀ _ hε.ne'
  rw [hcancel]
  change M < ENNReal.ofReal ((1 + Real.sqrt M.toReal) ^ 2)
  have hM : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  calc
    M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hm.ne).symm
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hM).mpr
      (by nlinarith [Real.sqrt_nonneg M.toReal, Real.sq_sqrt hM])

/-- Quantitative preterminal propagation of the physical Fourier charge for
small initial critical moment. This is an analytic input on the actual flow. -/
def SmallDataChargeControl {ν : ℝ} {a : Datum d}
    (w : AllDimensions.WholeSpaceInputs ν a) (ε : ℝ) (K : ℝ≥0) : Prop :=
  fieldMoment (d - 2) a.value < ENNReal.ofReal ((ε * ν) ^ 2) →
    ∀ t : ℝ, Active w.lifetime t →
      fieldCharge (w.velocity t) ≤ (K : ℝ≥0∞) * fieldCharge a.value

/-- A small-data Fourier propagation estimate makes the explicit viscosity
work for global regularity and for every nonnegative observation horizon. -/
theorem regular_and_peak_at_admission {ε : ℝ} (hε : 0 < ε) (a : Datum d)
    (w : AllDimensions.WholeSpaceInputs (admissionViscosity ε a) a)
    {K : ℝ≥0} (control : SmallDataChargeControl w ε K) :
    Regular (admissionViscosity ε a) a ∧ w.lifetime = ⊤ ∧
      ∀ H : ℝ, 0 ≤ H → peakLimit w.family H < ⊤ := by
  have hf := w.front.toEvolution
  have hsmall := small_at_admissionViscosity hε a (hf.initialMoment_lt_top (d - 2))
  have hc : fieldCharge a.value < ⊤ := hf.initialMoment_lt_top (d - 1)
  have hcap : (K : ℝ≥0∞) * fieldCharge a.value < ⊤ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top hc
  have hw := w.estimates.comparison hf
  have hglobal : w.lifetime = ⊤ := by
    by_contra hne
    obtain ⟨t, ht, hbefore, hlarge⟩ :=
      hw.barrier (lt_top_iff_ne_top.mpr hne) _ hcap
    exact (not_lt_of_ge (control hsmall t ⟨ht, hbefore⟩)) hlarge
  refine ⟨(regular_iff_top w.front).mpr hglobal, hglobal, ?_⟩
  intro H hH
  apply (peak_lt_top_iff_before w.family hw H hH).mpr
  rw [hglobal]
  exact ENNReal.ofReal_lt_top

/-- The three claims use the same initial datum, viscosity, observation
horizon, physical front and associated Friedrichs family. -/
def jointWindowClass (Q : Datum d → ℝ → ℝ) (ν : ℝ) :
    Set (SchwartzMap (Space d) (Space d)) :=
  {f | ∃ a : Datum d, a.value = f ∧ Regular ν a ∧
    ∃ w : AllDimensions.WholeSpaceInputs ν a,
      ENNReal.ofReal (Q a ν) < w.lifetime ∧ peakLimit w.family (Q a ν) < ⊤}

/-- The right-hand side is every divergence-free Schwartz field on Euclidean
space. The input family and its small-data estimate are required only at the
explicit viscosity assigned to each datum. -/
theorem monster_theorem (Q : Datum d → ℝ → ℝ)
    (hQ : ∀ (a : Datum d) (ν : ℝ), 0 < ν → 0 ≤ Q a ν)
    {ε : ℝ} (hε : 0 < ε)
    (inputs : ∀ a : Datum d, AllDimensions.WholeSpaceInputs (admissionViscosity ε a) a)
    (control : ∀ a : Datum d, ∃ K : ℝ≥0, SmallDataChargeControl (inputs a) ε K) :
    (⋃ v : {ν : ℝ // 0 < ν}, jointWindowClass Q v.val) =
      {f : SchwartzMap (Space d) (Space d) | ∀ x, divergence f x = 0} := by
  apply Set.Subset.antisymm
  · apply Set.iUnion_subset
    intro v f hf
    obtain ⟨a, rfl, _⟩ := hf
    exact a.divergence_free
  · intro f hf
    let a : Datum d := ⟨f, hf⟩
    let ν := admissionViscosity ε a
    have hν : 0 < ν := admissionViscosity_pos hε a
    obtain ⟨K, hK⟩ := control a
    obtain ⟨hreg, htop, hpeak⟩ :=
      regular_and_peak_at_admission hε a (inputs a) hK
    have hbefore : ENNReal.ofReal (Q a ν) < (inputs a).lifetime := by
      rw [htop]
      exact ENNReal.ofReal_lt_top
    exact Set.mem_iUnion.mpr ⟨⟨ν, hν⟩,
      ⟨a, rfl, hreg, inputs a, hbefore, hpeak (Q a ν) (hQ a ν hν)⟩⟩

end
end ModifiedNSE.Euclidean
