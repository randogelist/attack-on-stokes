import Spine.Bridges.CriticalGlobal
import Spine.Bridges.FourierPressure

namespace AttackOnStokes.Bridges.CriticalPressure
open MeasureTheory Set FourierTrace FourierProjection StokesSpectrum CriticalEndpoint
open scoped ENNReal InnerProductSpace Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 500000

variable {n : ℕ}

/-- The native wave vector already includes 2π. -/
def gradient (k : Velocity n) (p : ℂ) : Velocity n := (Complex.I * p) • k

/-- Scalar solution of the Fourier pressure Poisson equation for the actual
unprojected convection coefficient. The division convention fixes p̂(0)=0. -/
def pressure (k w : Velocity n) : ℂ := Complex.I * (⟪k,w⟫_ℂ / ((‖k‖^2:ℝ):ℂ))

theorem zero_mode (w : Velocity n) : pressure 0 w = 0 := by simp [pressure]

theorem decompose (k w : Velocity n) :
    ProjectedTensor.project k w = w + gradient k (pressure k w) := by
  rw [ProjectedTensor.project_formula]
  simp only [gradient,pressure,← mul_assoc,Complex.I_mul_I,neg_one_mul,neg_smul,sub_eq_add_neg]

/-- Relation with the ordinary gradient in the Fourier transform convention. -/
theorem gradient_wave (ξ : FourierPressure.Vec n) (p : ℂ) :
    gradient (FluxEnergy.wave ξ) p = FourierPressure.grad (FourierPressure.complexify ξ) p := by
  ext i
  simp [gradient,FluxEnergy.wave,FourierPressure.grad,FourierPressure.complexify]
  ring

variable {G : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
variable (μ : Measure G) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [μ.IsAddRightInvariant]

/-- Fourier divergence of the ordered convection tensor, before projection. -/
def divergence (k u v : G → Velocity n) (z : G) : Velocity n :=
  ∫ η, (Complex.I * ⟪k z,u η⟫_ℂ) • v (z-η) ∂μ

omit [SecondCountableTopology G] [SFinite μ] [μ.IsAddRightInvariant] in
/-- Two square-integrable velocity profiles define the unprojected convection at every frequency. -/
theorem integrable_div {u v : G → Velocity n} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (k : Velocity n) (z : G) :
    Integrable (fun η => (Complex.I * ⟪k,u η⟫_ℂ) • v (z-η)) μ := by
  have pres : MeasurePreserving (fun η => z-η) μ μ := by
    simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left μ z).comp (Measure.measurePreserving_neg μ)
  have shifted := hv.comp_measurePreserving pres
  have meas := (innerSL ℂ k).continuous.comp_aestronglyMeasurable hu.1
  refine ((hu.norm.integrable_mul shifted.norm).const_mul ‖k‖).mono'
    ((aestronglyMeasurable_const.mul meas).smul shifted.1) (.of_forall fun η => ?_)
  simp only [norm_smul,norm_mul,Complex.norm_I,one_mul,Pi.mul_apply,Function.comp_apply]
  calc
    ‖⟪k,u η⟫_ℂ‖ * ‖v (z-η)‖ ≤ (‖k‖ * ‖u η‖) * ‖v (z-η)‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm k (u η)) (norm_nonneg _)
    _ = _ := by ring

omit [SecondCountableTopology G] [SFinite μ] [μ.IsAddRightInvariant] in
/-- The native spatial flux is exactly the ordinary convection divergence
plus the pressure gradient calculated from this same convection. -/
theorem flux_eq {u v : G → Velocity n} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (k : G → Velocity n) (z : G) :
    ProjectedTensor.integral μ k u v z = divergence μ k u v z + gradient (k z) (pressure (k z) (divergence μ k u v z)) := by
  rw [← decompose]
  exact (ProjectedTensor.project (k z)).integral_comp_comm (integrable_div μ hu hv (k z) z)

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) (b : Bool)

/-- Residual ∂ₜu − νΔu in the actual weak graph's spectral coordinates. -/
def rate (r ν : ℝ) {T : ℝ} (x : Slab M T) (t : ℝ) :=
  coefficients M r (x.1.2.2 t + ν • D M b (x.1.2.1 t))

private theorem negate_raw (r : ℝ) (v : H M) :
    coefficients M r (-v) =ᵐ[M.μ] fun ξ => -coefficients M r v ξ := by
  filter_upwards [Lp.coeFn_neg v.1] with ξ h
  change M.m ξ ^ (-r/2) • (-v.1) ξ = -(M.m ξ ^ (-r/2) • v.1 ξ)
  rw [h]; exact smul_neg _ _

private theorem rate_eq (B : H M →L[ℝ] H M →L[ℝ] H M) (r : ℝ) {ν T : ℝ} (hT : 0 < T) (hν : 0 < ν)
    (x : Slab M T) (hx : solves M b (-B) hT hν x) (q : ℝ → H M) (hm : mid M x =ᵐ[volume.restrict (Icc 0 T)] q) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), rate M b r ν x t =ᵐ[M.μ] fun ξ => -coefficients M r (B (q t) (q t)) ξ := by
  filter_upwards [(solves_iff M b (-B) hT hν x).mp hx,hm] with t hs ht
  change x.1.2.2 t + ν • D M b (x.1.2.1 t) = -B (mid M x t) (mid M x t) at hs
  rw [ht] at hs
  unfold rate
  rw [hs]
  exact negate_raw M r _

namespace Euclidean
open SpatialFlux.Euclidean
variable (n : ℕ)
abbrev rawVelocity (q : H (m n)) := raw n q
abbrev div (q : H (m n)) := divergence volume (k n) (rawVelocity n q) (rawVelocity n q)
abbrev pHat (q : H (m n)) (ξ : FourierTrace.Euclidean (n+2)) := pressure (k n ξ) (div n q ξ)

theorem momentum {T ν : ℝ} (hT : 0<T) (hν : 0<ν) (x : Slab (m n) T)
    (hx : solves (m n) true (-(B n)) hT hν x) (q : ℝ → H (m n)) (hm : mid (m n) x =ᵐ[volume.restrict (Icc 0 T)] q) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ ξ ∂volume,
      rate (m n) true (SpatialFlux.target n) ν x t ξ + div n (q t) ξ +
        FourierPressure.grad (FourierPressure.complexify ξ) (pHat n (q t) ξ) = 0 := by
  filter_upwards [rate_eq (m n) true (B n) (SpatialFlux.target n) hT hν x hx q hm] with t ht
  filter_upwards [ht,coefficients_B n (q t) (q t)] with ξ hr hb
  have he := flux_eq volume ((input n).mem (q t)) ((input n).mem (q t)) (k n) ξ
  rw [← gradient_wave, add_assoc, ← he, hr, hb]
  exact neg_add_cancel _

end Euclidean

namespace Periodic
open SpatialFlux.Periodic
variable (n : ℕ)
abbrev rawVelocity (q : H (m n false)) := raw n false q
abbrev div (q : H (m n false)) := divergence Measure.count (k n) (rawVelocity n q) (rawVelocity n q)
abbrev pHat (q : H (m n false)) (ξ : SpatialFlux.Periodic.G n) := pressure (k n ξ) (div n q ξ)

theorem zero_pressure (q : H (m n false)) : pHat n q 0 = 0 := by
  have hk : k n 0 = 0 := by ext i; simp [k,FluxEnergy.wave]
  unfold pHat
  rw [hk, zero_mode]

theorem momentum {T ν : ℝ} (hT : 0<T) (hν : 0<ν) (x : Slab (m n false) T)
    (hx : solves (m n false) true (-(B n false)) hT hν x) (q : ℝ → H (m n false))
    (hm : mid (m n false) x =ᵐ[volume.restrict (Icc 0 T)] q) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ ξ : FourierTrace.Lattice (n+2),
      rate (m n false) true (SpatialFlux.target n) ν x t ξ + div n (q t) ξ.1 +
        gradient (k n ξ.1) (pHat n (q t) ξ.1) = 0 := by
  filter_upwards [rate_eq (m n false) true (B n false) (SpatialFlux.target n) hT hν x hx q hm] with t ht
  intro ξ
  have hr : rate (m n false) true (SpatialFlux.target n) ν x t ξ =
      -coefficients (m n false) (SpatialFlux.target n) (B n false (q t) (q t)) ξ := Measure.ae_count_iff.mp ht ξ
  have hb := Measure.ae_count_iff.mp (coefficients_B n false (q t) (q t)) ξ
  have he := flux_eq Measure.count ((input n false).mem (q t)) ((input n false).mem (q t)) (k n) ξ.1
  rw [add_assoc, ← he, hr]
  exact (neg_add_eq_zero.mpr hb)

end Periodic
#print axioms Euclidean.momentum
#print axioms Periodic.momentum
end
end AttackOnStokes.Bridges.CriticalPressure
