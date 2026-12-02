import ModifiedNSE.AllDimensions
import FourierMomentBounds
import MethbokeAddon.R3Ehrenfest.Contracts

open MeasureTheory Set
open scoped ENNReal

namespace D1Transfer
open ModifiedNSE
open MethbokeAddon

/-- The dimensional Euclidean statement at dimension three supplies the
literal H0108 whole-space statement. -/
theorem dimensional_three_implies_literal (ν : ℝ)
    (h : AllDimensions.NSE_A 3 ν) : R3Ehrenfest.NSE_A ν := by
  intro a
  obtain ⟨u, p, e⟩ := h ⟨a.value, a.divergence_free⟩
  have active (t : ℝ) (ht : 0 ≤ t) : Euclidean.Active ⊤ t :=
    ⟨ht, ENNReal.ofReal_lt_top⟩
  have hs : {z : ℝ × Euclidean.Space 3 | Euclidean.Active ⊤ z.1} =
      SingularClosure.forwardSpacetime := by
    ext z
    constructor
    · exact fun hz => hz.1
    · exact fun hz => active z.1 hz
  refine ⟨u, p, ⟨hs ▸ e.velocity_smooth, hs ▸ e.pressure_smooth,
    fun t ht => e.solenoidal t (active t ht),
    fun t ht => e.equation t (active t ht), e.initial, ?_⟩⟩
  obtain ⟨B, hB⟩ := e.energy_bound
  refine ⟨(B : ℝ), B.coe_nonneg, ?_⟩
  intro t ht
  have hbound := hB t (active t ht)
  let f : Euclidean.Space 3 → ℝ := fun x => ‖u t x‖ ^ 2
  have hfcont : Continuous f := by
    have hu := (hs ▸ e.velocity_smooth).continuousOn
    have hslice : Continuous (fun x : Euclidean.Space 3 => u t x) :=
      hu.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ht)
    exact hslice.norm.pow 2
  have hf0 : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall (fun _ => sq_nonneg _)
  have hfinite : (∫⁻ x, ENNReal.ofReal (f x)) < ∞ :=
    lt_of_le_of_lt hbound ENNReal.coe_lt_top
  refine ⟨⟨hfcont.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hf0]
    exact hfinite
  · rw [integral_eq_lintegral_of_nonneg_ae hf0 hfcont.aestronglyMeasurable]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hbound

#print axioms dimensional_three_implies_literal
/-- The literal energy contract puts every active velocity slice in L². -/
theorem literal_three_finite_slices {ν : ℝ} {a : R3Ehrenfest.SmoothDatum}
    {u : SingularClosure.Velocity} {p : SingularClosure.Pressure}
    (h : R3Ehrenfest.GlobalSmoothNSE ν a u p) :
    ∀ t, Euclidean.Active ⊤ t → Euclidean.FiniteSlice (u t) := by
  intro t ht i
  have hu : Continuous (fun x : Euclidean.Space 3 => u t x) :=
    h.velocity_smooth.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ht.1)
  obtain ⟨_, _, henergy⟩ := h.finite_energy
  have huLp := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).2
    (henergy t ht.1).1
  refine huLp.of_le (f := Euclidean.vectorComponent (u t) i) ?_ ?_
  · apply Continuous.aestronglyMeasurable
    unfold Euclidean.vectorComponent
    fun_prop
  · exact Filter.Eventually.of_forall (fun x => by
      simpa [Euclidean.vectorComponent] using PiLp.norm_apply_le (u t x) i)

/-- For the reverse implication the only additional analytic inputs are the
compact-window Fourier moments of the chosen literal witness. -/
theorem literal_three_regular_of_moments (ν : ℝ)
    (a : R3Ehrenfest.SmoothDatum)
    {u : SingularClosure.Velocity} {p : SingularClosure.Pressure}
    (h : R3Ehrenfest.GlobalSmoothNSE ν a u p)
    (moments : ∀ m : ℕ, Physical.CompactWindowBounds
      (fun t => Euclidean.fieldMoment m (u t)) ⊤) :
    Euclidean.Regular ν ⟨a.value, a.divergence_free⟩ := by
  have hs : {z : ℝ × Euclidean.Space 3 | Euclidean.Active ⊤ z.1} =
      SingularClosure.forwardSpacetime := by
    ext z
    constructor
    · exact fun hz => hz.1
    · exact fun hz => ⟨hz, ENNReal.ofReal_lt_top⟩
  refine ⟨u, p, ⟨by simp, hs.symm ▸ h.velocity_smooth,
    hs.symm ▸ h.pressure_smooth, h.initial,
    fun t ht => h.divergence_free t ht.1,
    fun t ht => h.equation t ht.1, ?_, moments, ?_⟩⟩
  · exact literal_three_finite_slices h
  · obtain ⟨B, hB, henergy⟩ := h.finite_energy
    refine ⟨Real.toNNReal B, ?_⟩
    intro t ht
    obtain ⟨hi, hle⟩ := henergy t ht.1
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hle

#print axioms literal_three_regular_of_moments

/-- If each literal datum has a global witness with the compact Fourier
moments, the dimensional and literal universal whole-space claims agree. -/
theorem dimensional_euclidean_three_iff_literal_of_moments (ν : ℝ)
    (admitMoments : R3Ehrenfest.NSE_A ν →
      ∀ a : R3Ehrenfest.SmoothDatum,
        ∃ (u : SingularClosure.Velocity) (p : SingularClosure.Pressure),
          R3Ehrenfest.GlobalSmoothNSE ν a u p ∧
            ∀ m : ℕ, Physical.CompactWindowBounds
              (fun t => Euclidean.fieldMoment m (u t)) ⊤) :
    AllDimensions.NSE_A 3 ν ↔ R3Ehrenfest.NSE_A ν := by
  refine ⟨dimensional_three_implies_literal ν, ?_⟩
  intro h a
  let b : R3Ehrenfest.SmoothDatum := ⟨a.value, a.divergence_free⟩
  obtain ⟨u, p, hg, hm⟩ := admitMoments h b
  exact literal_three_regular_of_moments ν b hg hm

#print axioms dimensional_euclidean_three_iff_literal_of_moments

/-- The literal witness yields a native witness once its Bessel-weighted
Fourier components are bounded on compact time windows. -/
theorem literal_three_regular_of_bessel_fourier (ν : ℝ)
    (a : R3Ehrenfest.SmoothDatum)
    {u : SingularClosure.Velocity} {p : SingularClosure.Pressure}
    (h : R3Ehrenfest.GlobalSmoothNSE ν a u p)
    (bounds : ∀ (k : ℕ) (H : ℝ), 0 ≤ H →
      ∃ K : ℝ≥0∞, K < ⊤ ∧ ∀ t ∈ Set.Icc (0 : ℝ) H,
        ∀ (ht : Euclidean.FiniteSlice (u t)) (i : Fin 3),
          eLpNorm (fun x : Euclidean.Space 3 =>
            ((1 + ‖x‖ ^ 2) ^ k : ℝ) •
              (Lp.fourierTransformₗᵢ (Euclidean.Space 3) ℂ)
                ((ht i).toLp (Euclidean.vectorComponent (u t) i)) x) 2 volume ≤ K) :
    Euclidean.Regular ν ⟨a.value, a.divergence_free⟩ := by
  apply literal_three_regular_of_moments ν a h
  exact fieldWindowBounds_of_bessel_fourier ⊤ u (literal_three_finite_slices h)
    (fun k H hH _ => bounds k H hH)

#print axioms literal_three_finite_slices
#print axioms literal_three_regular_of_bessel_fourier

end D1Transfer
