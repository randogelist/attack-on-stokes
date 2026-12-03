import Spine.Bridges.CriticalGraphBudget
import Spine.Bridges.HomogeneousDiagonal
namespace AttackOnStokes.Bridges.CriticalGraphAction
open MeasureTheory Set FourierTrace StokesSpectrum SpectralInterpolation CriticalMetric CriticalGraphBudget
open scoped ENNReal InnerProductSpace Interval
noncomputable section
variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)
variable (b : Bool) (q : ℕ)
abbrev W := physical M b
abbrev Z (u : H M) := Q (W M b) (q+1) (middle M u)

/-- Exact homogeneous midpoint interpolation, including arbitrarily small
Euclidean frequencies and all endpoint orders on the mean-zero lattice. -/
theorem quartic (u : H M) :
    ‖Z M b q u‖^4 ≤ ‖Q (W M b) q (J M u)‖^2 * magnitude M (W M b) q b u := by
  let V := W M b
  let f (ξ : α) := ‖coefficients M ((q:ℝ)/2+1) u ξ‖ₑ
  have E := HomogeneousDiagonal.interpolation M.μ V.ρ V.meas V.nonneg q f (FluxNorm.raw_measurable _ _ _).enorm
  have mid : SobolevProduct.energy M.μ V.ρ (q+1) f = ‖Z M b q u‖ₑ^2 := by
    rw [← energy]
    apply lintegral_congr_ae; filter_upwards [read_middle M ((q:ℝ)/2) u] with ξ h
    change (SobolevProduct.factor (q+1) (V.ρ ξ)*‖coefficients M ((q:ℝ)/2+1) u ξ‖ₑ)^2 = (SobolevProduct.factor (q+1) (V.ρ ξ)*‖coefficients M (((q+1:ℕ):ℝ)/2) (middle M u) ξ‖ₑ)^2
    rw [show (((q+1:ℕ):ℝ)/2)=(q:ℝ)/2+1/2 by push_cast; ring,h]
  rw [mid,raw_low V q u,raw_high b q u] at E
  have h := ENNReal.toReal_mono (by finiteness) E
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,toReal_enorm,← pow_mul,magnitude] using h

/-- Prefix-by-prefix action bound from the rough graph energy budget, with
the registered μ⁴/(2δ) constant and the actual homogeneous midpoint norm. -/
theorem action {T δ : ℝ} (hT : 0 < T) (hδ : 0<δ) (x : slab M T)
    (bound : ∀ t ∈ Icc 0 T, (size M (W M b) q hT x t)^2 +
      2*δ*(∫ r in Icc 0 t, magnitude M (W M b) q b (x.1.2.1 r)) ≤ (μ M (W M b) q x)^2)
    (t : ℝ) (ht : t∈Icc 0 T) :
    IntegrableOn (fun r => ‖Z M b q (x.1.2.1 r)‖^4) (Icc 0 t) ∧
    (∫ r in Icc 0 t, ‖Z M b q (x.1.2.1 r)‖^4) ≤ (μ M (W M b) q x)^4/(2*δ) := by
  let U := μ M (W M b) q x
  let A (r : ℝ) := magnitude M (W M b) q b (x.1.2.1 r)
  have sup (r : ℝ) (hr : r∈Icc 0 T) : (size M (W M b) q hT x r)^2 ≤ U^2 := by
    have nonneg : 0 ≤ ∫ s in Icc 0 r, A s := integral_nonneg (fun _ => sq_nonneg _)
    have h := bound r hr; change _ + 2*δ*(∫ s in Icc 0 r, A s) ≤ U^2 at h
    nlinarith
  have diss : 2*δ*(∫ r in Icc 0 t, A r) ≤ U^2 := by linarith [bound t ht,sq_nonneg (size M (W M b) q hT x t)]
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have raw := (Lp.memLp x.1.2.1).mono_measure (Measure.restrict_mono hs le_rfl)
  let V := W M b
  have int : IntegrableOn A (Icc 0 t) := ((G M b).comp_memLp' ((Q V q).comp_memLp' raw)).integrable_norm_pow (p:=2) (by decide)
  have dom : ∀ᵐ r ∂volume.restrict (Icc 0 t), ‖Z M b q (x.1.2.1 r)‖^4 ≤ U^2*A r := by
    filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) (StokesEvaluation.trace_ae (scale M) hT x),ae_restrict_mem measurableSet_Icc] with r h hr
    have l := sup r (hs hr)
    have eq : size M (W M b) q hT x r=‖Q V q (J M (x.1.2.1 r))‖ := congrArg (fun z : H M => ‖Q V q z‖) h
    rw [eq] at l; exact (quartic M b q _).trans (mul_le_mul_of_nonneg_right l (sq_nonneg _))
  have hi : IntegrableOn (fun r => ‖Z M b q (x.1.2.1 r)‖^4) (Icc 0 t) := by
    apply (int.const_mul (U^2)).mono' (((Q V (q+1)).comp_memLp' ((middle M).comp_memLp' raw)).1.norm.pow 4)
    filter_upwards [dom] with r h
    change ‖‖Z M b q (x.1.2.1 r)‖^4‖ ≤ _
    rwa [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  refine ⟨hi,(integral_mono_ae hi (int.const_mul (U^2)) dom).trans ?_⟩
  rw [integral_const_mul]; apply (le_div_iff₀ (by positivity : 0<2*δ)).mpr
  change U^2*(∫ r in Icc 0 t, A r)*(2*δ) ≤ U^4
  calc _ = U^2*(2*δ*(∫ r in Icc 0 t, A r)) := by ring
       _ ≤ U^2*U^2 := mul_le_mul_of_nonneg_left diss (sq_nonneg _)
       _ = _ := by ring

#print axioms quartic
#print axioms action
end
end AttackOnStokes.Bridges.CriticalGraphAction