import Spine.Bridges.CriticalInteriorPhysical
import PriorityIdentities.FouriermanLattice
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

namespace AttackOnStokes.Bridges.CriticalVelocityIntegrability

open MeasureTheory Set FourierTrace StokesSpectrum CriticalMetric CriticalSmoothingTrace CriticalEndpoint
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1100000

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {M : Model d Ω}

private theorem polynomial (W : Radius M) (u : H M) (hm : ∀ j, moment W j u) (j k : ℕ) :
    MemLp (fun ξ => ((1+W.ρ ξ)^j * (W.ρ ξ)^k) * ‖u.val ξ‖) 2 M.μ := by
  induction j generalizing k with
  | zero =>
    simpa only [pow_zero, one_mul, norm_smul, Real.norm_of_nonneg (pow_nonneg (W.nonneg _) _)] using
      (hm k).norm
  | succ j ih =>
    apply ((ih k).add (ih (k+1))).ae_eq
    filter_upwards with ξ
    dsimp only [Pi.add_apply]
    rw [pow_succ (1+W.ρ ξ), pow_succ (W.ρ ξ)]
    ring

private theorem inv_memLp {μ : Measure Ω} (f : Ω → ℝ) (hi : Integrable f μ)
    (bounds : ∀ ξ, f ξ ∈ Icc 0 1) : MemLp f 2 μ := by
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  apply hi.mono' (hi.aestronglyMeasurable.pow 2)
  filter_upwards with ξ
  change ‖f ξ ^ 2‖ ≤ f ξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [mul_nonneg (bounds ξ).1 (sub_nonneg.mpr (bounds ξ).2)]

/-- A square-integrable inverse polynomial frequency weight converts strong
Hilbert moments of the trace to every integrable moment of the raw velocity. -/
theorem weighted (W : Radius M) (freqNorm : Ω → ℝ) (hfreq : Measurable freqNorm)
    (bound : ∀ ξ, freqNorm ξ ∈ Icc 0 (W.ρ ξ)) (N : ℕ)
    (decay : MemLp (fun ξ => ((1+W.ρ ξ)^N)⁻¹) 2 M.μ)
    (u : H M) (s : ℝ) (hs : 0 ≤ s) (hm : ∀ j, moment W j u) (j : ℕ) :
    Integrable (fun ξ => (1+freqNorm ξ)^j * ‖coefficients M s u ξ‖) M.μ := by
  have large : MemLp (fun ξ => (1+W.ρ ξ)^(j+N) * ‖u.val ξ‖) 2 M.μ := by
    simpa only [pow_zero, mul_one] using polynomial W u hm (j+N) 0
  have h := (memLp_one_iff_integrable.mp (large.mul decay : MemLp _ 1 M.μ))
  apply h.mono' ((((measurable_const.add hfreq).pow_const j).mul (FluxNorm.raw_measurable M s u).norm).aestronglyMeasurable)
  filter_upwards with ξ
  have hv : ‖coefficients M s u ξ‖ ≤ ‖u.val ξ‖ := by
    rw [coefficients, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (M.one_le ξ)) _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (M.one_le ξ) (by linarith))
  have pos : 0 < 1+W.ρ ξ := by linarith [W.nonneg ξ]
  have pf : 0 ≤ 1+freqNorm ξ := by linarith [(bound ξ).1]
  change ‖(1+freqNorm ξ)^j * ‖coefficients M s u ξ‖‖ ≤ ((1+W.ρ ξ)^N)⁻¹ * ((1+W.ρ ξ)^(j+N) * ‖u.val ξ‖)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg pf _) (norm_nonneg _))]
  calc
    _ ≤ (1+W.ρ ξ)^j * ‖u.val ξ‖ := mul_le_mul
      (pow_le_pow_left₀ pf (by linarith [(bound ξ).2]) j) hv (norm_nonneg _) (pow_nonneg pos.le _)
    _ = _ := by
      rw [pow_add]
      field_simp [pos.ne']

private theorem euclidean_wave (ξ : Euclidean d) : (physical (euclidean d) true).ρ ξ = 2*Real.pi*‖ξ‖ := by
  change Real.sqrt ((1+4*Real.pi^2*‖ξ‖^2)-1) = _
  rw [show (1+4*Real.pi^2*‖ξ‖^2)-1 = (2*Real.pi*‖ξ‖)^2 by ring, Real.sqrt_sq (by positivity)]

/-- Euclidean wavenumbers dominate ordinary frequencies and supply a
square-integrable reciprocal polynomial. -/
theorem euclidean_weights (d : ℕ) :
    (∀ ξ : Euclidean d, ‖ξ‖ ∈ Icc 0 ((physical (FourierTrace.euclidean d) true).ρ ξ)) ∧
    ∃ N : ℕ, MemLp (fun ξ => ((1+(physical (FourierTrace.euclidean d) true).ρ ξ)^N)⁻¹) 2 volume := by
  let W := physical (FourierTrace.euclidean d) true
  have bounds (ξ : Euclidean d) : ‖ξ‖ ∈ Icc 0 (W.ρ ξ) :=
    ⟨norm_nonneg _,by rw [euclidean_wave]; nlinarith [mul_nonneg (show 0 ≤ 2*Real.pi-1 by linarith [Real.pi_gt_three]) (norm_nonneg ξ)]⟩
  refine ⟨bounds, d+1, ?_⟩
  apply inv_memLp
  · have H := integrable_one_add_norm (μ := (volume : Measure (Euclidean d))) (r := ((d+1:ℕ):ℝ))
      (by simp : (Module.finrank ℝ (Euclidean d) : ℝ) < ((d+1:ℕ):ℝ))
    apply H.mono' (W.meas.const_add 1 |>.pow_const (d+1) |>.inv |>.aestronglyMeasurable)
    filter_upwards with ξ
    have pos : 0 < 1+W.ρ ξ := by linarith [W.nonneg ξ]
    change ‖((1+W.ρ ξ)^(d+1))⁻¹‖ ≤ (1+‖ξ‖)^(-((d+1:ℕ):ℝ))
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg pos.le _)), Real.rpow_neg (by positivity), Real.rpow_natCast]
    exact inv_anti₀ (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) (by linarith [(bounds ξ).2]) _)
  · intro ξ
    have one : 1 ≤ (1+W.ρ ξ)^(d+1) := one_le_pow₀ (by linarith [W.nonneg ξ])
    exact ⟨inv_nonneg.mpr (zero_le_one.trans one),inv_le_one_of_one_le₀ one⟩

/-- Polynomial L¹ velocity moments in the whole-space Fourier convention. -/
theorem euclidean (u : H (FourierTrace.euclidean d)) (s : ℝ) (hs : 0 ≤ s)
    (hm : ∀ j, moment (physical _ true) j u) (j : ℕ) :
    Integrable (fun ξ => (1+‖ξ‖)^j * ‖coefficients _ s u ξ‖) := by
  obtain ⟨bounds,N,decay⟩ := euclidean_weights d
  exact weighted (physical _ true) _ measurable_norm bounds N decay u s hs hm j

open Mejor.Fourierman

/-- The frequency in the ordinary inverse Fourier phase on the unit torus. -/
def latticeFrequency (k : Fin d → ℤ) : FourierTrace.Euclidean d :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

private theorem lattice_length (k : Fin d → ℤ) : fouriermanLatticeLength k = ‖latticeFrequency k‖ := by
  unfold fouriermanLatticeLength
  rw [← Real.sqrt_sq (norm_nonneg (latticeFrequency k)), EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem periodic_wave (hom : Bool) (k : Lattice d) :
    (physical (FourierTrace.periodic d hom) (!hom)).ρ k = 2*Real.pi*fouriermanLatticeLength k.val := by
  change Real.sqrt (((if hom then 0 else 1)+latticeEigen k) - (if !hom then 1 else 0)) = _
  have e : (if hom then 0 else 1) + latticeEigen k - (if !hom then 1 else 0) = latticeEigen k := by
    cases hom <;> simp
  rw [e]
  unfold latticeEigen fouriermanLatticeLength
  rw [show 4*Real.pi^2 = (2*Real.pi)^2 by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- The nonzero lattice has the same reciprocal-polynomial integrability
in either Sobolev chart. -/
theorem periodic_weights (d : ℕ) (hom : Bool) :
    (∀ k : Lattice d, ‖latticeFrequency k.val‖ ∈ Icc 0 ((physical (FourierTrace.periodic d hom) (!hom)).ρ k)) ∧
    ∃ N : ℕ, MemLp (fun k => ((1+(physical (FourierTrace.periodic d hom) (!hom)).ρ k)^N)⁻¹) 2 Measure.count := by
  let W := physical (FourierTrace.periodic d hom) (!hom)
  let N := (d-1)+2
  have bounds (k : Lattice d) : ‖latticeFrequency k.val‖ ∈ Icc 0 (W.ρ k) := by
    refine ⟨norm_nonneg _, ?_⟩
    rw [periodic_wave, lattice_length]
    nlinarith [mul_nonneg (show 0 ≤ 2*Real.pi-1 by linarith [Real.pi_gt_three]) (norm_nonneg (latticeFrequency k.val))]
  refine ⟨bounds, 2*N, ?_⟩
  apply inv_memLp
  · apply integrable_count_iff.mpr
    have H := (fourierman_lattice_resolvent_summable d).subtype {k | k ≠ 0}
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ H
    intro k
    have pos := W.nonneg k
    have hp : 0 < 1+(W.ρ k)^2 := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    change ((1+W.ρ k)^(2*N))⁻¹ ≤ ((1+(2*Real.pi*fouriermanLatticeLength k.val)^2)^N)⁻¹
    rw [← periodic_wave hom k, pow_mul]
    exact inv_anti₀ (pow_pos hp _) (pow_le_pow_left₀ hp.le (by nlinarith) N)
  · intro k
    have one : 1 ≤ (1+W.ρ k)^(2*N) := one_le_pow₀ (by linarith [W.nonneg k])
    exact ⟨inv_nonneg.mpr (zero_le_one.trans one),inv_le_one_of_one_le₀ one⟩

/-- Polynomial L¹ velocity moments on the nonzero lattice in both physical charts. -/
theorem periodic_sub (hom : Bool) (u : H (FourierTrace.periodic d hom)) (s : ℝ) (hs : 0 ≤ s)
    (hm : ∀ j, moment (physical _ (!hom)) j u) (j : ℕ) :
    Integrable (fun k : Lattice d => (1+‖latticeFrequency k.val‖)^j * ‖coefficients _ s u k‖) Measure.count := by
  obtain ⟨bounds,N,decay⟩ := periodic_weights d hom
  exact weighted (physical _ (!hom)) _ (measurable_of_countable _) bounds N decay u s hs hm j

/-- Extension by the zero mean mode preserves counting-measure integrability. -/
theorem integrable_full_lattice {E : Type*} [NormedAddCommGroup E] (f : (Fin d → ℤ) → E)
    (h0 : f 0 = 0) (h : Integrable (fun k : Lattice d => f k.val) Measure.count) :
    Integrable f Measure.count := by
  apply integrable_count_iff.mpr
  have hh := (summable_subtype_iff_indicator (s := {k : Fin d → ℤ | k ≠ 0}) (f := fun k => ‖f k‖)).mp
    (integrable_count_iff.mp h)
  apply hh.congr
  intro k
  by_cases hk : k = 0
  · subst k; simp [h0]
  · simp [Set.indicator_of_mem, hk]

/-- At almost every time on any slab, the raw velocity from the middle
graph channel equals the raw velocity of its continuous trace. -/
theorem middle_trace (s : ℝ) {T : ℝ} (hT : 0 < T) (x : Slab M T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      coefficients M (s+1/2) (mid M x t) =ᵐ[M.μ] coefficients M s (trace M hT x t) := by
  filter_upwards [StokesEvaluation.trace_ae (scale M) hT x] with t ht
  have htrace : trace M hT x t = J M (x.1.2.1 t) := ht
  rw [htrace]
  apply (SpectralInterpolation.read_middle M s (x.1.2.1 t)).trans
  filter_upwards [multiplier_ae M (lower M) (x.1.2.1 t)] with ξ hh
  unfold coefficients
  rw [hh, smul_smul]
  congr 1
  change M.m ξ ^ (-(s+1)/2) = M.m ξ ^ (-s/2) * (Real.sqrt (M.m ξ))⁻¹
  have hp := zero_lt_one.trans_le (M.one_le ξ)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hp.le, ← Real.rpow_add hp]
  congr 1
  ring

private theorem positive_ae (T : ℝ) : ∀ᵐ t ∂volume.restrict (Icc 0 T), t ∈ Ioc 0 T := by
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc : Ioc (0:ℝ) T =ᵐ[volume] Icc 0 T)]
  exact ae_restrict_mem measurableSet_Ioc

/-- All velocity moment hypotheses of physical momentum hold together on
almost every time slice of the actual unforced Euclidean graph. -/
theorem euclidean_middle (n : ℕ) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Slab (SpatialFlux.Euclidean.m n) T)
    (hx : solves _ true (-(SpatialFlux.Euclidean.B n)) hT hν x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ j : ℕ,
      Integrable (fun ξ => (1+‖ξ‖)^j * ‖SpatialFlux.Euclidean.raw n (mid _ x t) ξ‖) := by
  let M := SpatialFlux.Euclidean.m n
  let s : ℝ := (n:ℝ)/2
  have ha : SpatialFlux.alpha n = s+1/2 := by dsimp [SpatialFlux.alpha,s]; ring
  filter_upwards [positive_ae T, middle_trace (M := M) s hT x] with t ht he j
  have hi := euclidean (trace M hT x t) s (by dsimp [s]; positivity)
    (CriticalInteriorPhysical.euclidean_slab n hT hν x hx t ht) j
  apply hi.congr
  filter_upwards [he] with ξ h
  change _ = _ * ‖coefficients M (SpatialFlux.alpha n) (mid M x t) ξ‖
  rw [ha,h]

/-- On the mean-zero torus the same moments hold for the full lattice
coefficient used by the physical convolution, including its zero extension. -/
theorem periodic_middle (n : ℕ) {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Slab (SpatialFlux.Periodic.m n false) T)
    (hx : solves _ true (-(SpatialFlux.Periodic.B n false)) hT hν x) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ j : ℕ, Integrable (fun k : Fin (n+2) → ℤ =>
      (1+‖latticeFrequency k‖)^j * ‖SpatialFlux.Periodic.raw n false (mid _ x t) k‖) Measure.count := by
  let M := SpatialFlux.Periodic.m n false
  let s : ℝ := (n:ℝ)/2
  have ha : SpatialFlux.alpha n = s+1/2 := by dsimp [SpatialFlux.alpha,s]; ring
  filter_upwards [positive_ae T, middle_trace (M := M) s hT x] with t ht he j
  apply integrable_full_lattice _ (by simp [SpatialFlux.Periodic.raw_zero])
  have hi := periodic_sub false (trace M hT x t) s (by dsimp [s]; positivity)
    (CriticalInteriorPhysical.periodic_slab n false hT hν x hx t ht) j
  apply hi.congr
  filter_upwards [he] with k hk
  rw [SpatialFlux.Periodic.raw_sub]
  change _ = _ * ‖coefficients M (SpatialFlux.alpha n) (mid M x t) k‖
  rw [ha,hk]

#print axioms euclidean_middle
#print axioms periodic_middle

#print axioms periodic_sub
#print axioms integrable_full_lattice
#print axioms middle_trace

#print axioms weighted
#print axioms euclidean
end
end AttackOnStokes.Bridges.CriticalVelocityIntegrability
