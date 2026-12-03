import Spine.Bridges.CriticalSmoothingTrace
import Spine.Bridges.PeriodicFlux

namespace AttackOnStokes.Bridges.CriticalFluxPhase

open MeasureTheory FourierTrace FourierProjection StokesSpectrum GraphPhaseRegularity
open scoped ENNReal InnerProductSpace
noncomputable section

private def phase (h r : ℝ) : ℂ := Complex.exp ((h : ℂ) * ((r : ℂ) * Complex.I))

private theorem phase_sub (h x y : ℝ) : phase h y * phase h (x-y) = phase h x := by
  rw [phase,phase,phase,← Complex.exp_add]
  push_cast
  ring_nf

private theorem flux_phase {d : ℕ} (a b : ℂ) (k u v : Velocity d) :
    ProjectedTensor.flux k (a • u) (b • v) = (a*b) • ProjectedTensor.flux k u v := by
  unfold ProjectedTensor.flux
  rw [inner_smul_right,smul_smul,← map_smul,smul_smul]
  congr 2
  ring

private theorem integral_phase {Ω : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [SecondCountableTopology Ω] (μ : Measure Ω) [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {d : ℕ} (k : Ω → Velocity d)
    (q : Ω → ℝ) (sub : ∀ x y, q (x-y) = q x - q y) (h : ℝ)
    {u v u' v' : Ω → Velocity d} (hu : u' =ᵐ[μ] fun x => phase h (q x) • u x)
    (hv : v' =ᵐ[μ] fun x => phase h (q x) • v x) (z : Ω) :
    ProjectedTensor.integral μ k u' v' z = phase h (q z) • ProjectedTensor.integral μ k u v z := by
  rw [FluxAlgebra.congr_ae μ k hu hv z]
  simp only [ProjectedTensor.integral,← integral_smul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [flux_phase,sub,phase_sub]

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (M : Model d Ω) {W : CriticalMetric.Radius M}

private theorem coefficients_translate (D : CriticalSmoothingTrace.Direction W) (r : ℝ) (u : H M) (h : ℝ) :
    coefficients M r (translate M D.q D.meas D.odd u h) =ᵐ[M.μ]
      fun ξ => phase h (D.q ξ) • coefficients M r u ξ := by
  filter_upwards [translate_ae M D.q D.meas D.odd u h] with ξ hξ
  simp only [coefficients,hξ,phase]
  exact smul_comm _ _ _

private theorem eq_of_coefficients (r : ℝ) {a b : H M}
    (eq : coefficients M r a =ᵐ[M.μ] coefficients M r b) : a = b := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [eq] with ξ hξ
  have pos : 0 < M.m ξ ^ (-r/2) := Real.rpow_pos_of_pos (zero_lt_one.trans_le (M.one_le ξ)) _
  have := congrArg (fun v : Velocity d => (M.m ξ ^ (-r/2))⁻¹ • v) hξ
  simpa only [coefficients,smul_smul,inv_mul_cancel₀ pos.ne',one_smul] using this

/-- Spatial translations commute with the actual Euclidean projected advection map. -/
theorem euclidean (n : ℕ) (i : Fin (n+2)) (h : ℝ) (u v : H (FourierTrace.euclidean (n+2))) :
    let M := FourierTrace.euclidean (n+2)
    let D := CriticalSmoothingTrace.euclideanDirection i
    let shift := fun w => translate M D.q D.meas D.odd w h
    shift (SpatialFlux.Euclidean.B n u v) = SpatialFlux.Euclidean.B n (shift u) (shift v) := by
  let M := FourierTrace.euclidean (n+2)
  let D := CriticalSmoothingTrace.euclideanDirection i
  let shift (w : H M) := translate M D.q D.meas D.odd w h
  change shift _ = SpatialFlux.Euclidean.B n (shift u) (shift v)
  apply eq_of_coefficients M (SpatialFlux.target n)
  have conv (z : FourierTrace.Euclidean (n+2)) :
      SpatialFlux.Euclidean.output n (shift u) (shift v) z =
        phase h (D.q z) • SpatialFlux.Euclidean.output n u v z := by
    exact integral_phase volume (SpatialFlux.Euclidean.k n) D.q
      (fun x y => by change 2*Real.pi*(x i-y i) = _; dsimp [D,CriticalSmoothingTrace.euclideanDirection]; ring)
      h (coefficients_translate M D (SpatialFlux.alpha n) u h)
      (coefficients_translate M D (SpatialFlux.alpha n) v h) z
  filter_upwards [coefficients_translate M D (SpatialFlux.target n) (SpatialFlux.Euclidean.B n u v) h,
    SpatialFlux.Euclidean.coefficients_B n u v, SpatialFlux.Euclidean.coefficients_B n (shift u) (shift v)]
    with ξ ha hb hc
  exact ha.trans ((congrArg (fun z => phase h (D.q ξ) • z) hb).trans ((conv ξ).symm.trans hc.symm))

/-- The native periodic nonlinearity uses the full lattice with its zero mode filled by zero.
Its translation covariance holds in both Sobolev charts. -/
theorem periodic (n : ℕ) (hom : Bool) (i : Fin (n+2)) (h : ℝ) (u v : H (FourierTrace.periodic (n+2) hom)) :
    let M := FourierTrace.periodic (n+2) hom
    let D := CriticalSmoothingTrace.periodicDirection hom i
    let shift := fun w => translate M D.q D.meas D.odd w h
    shift (SpatialFlux.Periodic.B n hom u v) = SpatialFlux.Periodic.B n hom (shift u) (shift v) := by
  let M := FourierTrace.periodic (n+2) hom
  let D := CriticalSmoothingTrace.periodicDirection hom i
  let shift (w : H M) := translate M D.q D.meas D.odd w h
  let q (x : Fin (n+2) → ℤ) := 2*Real.pi*(x i : ℝ)
  change shift _ = SpatialFlux.Periodic.B n hom (shift u) (shift v)
  have raw (w : H M) : SpatialFlux.Periodic.raw n hom (shift w) =ᵐ[Measure.count]
      fun x => phase h (q x) • SpatialFlux.Periodic.raw n hom w x := by
    apply Measure.ae_count_iff.mpr
    intro x
    by_cases hz : x = 0
    · simp [hz,SpatialFlux.Periodic.raw_zero]
    · have eq := Measure.ae_count_iff.mp (coefficients_translate M D (SpatialFlux.alpha n) w h) ⟨x,hz⟩
      simpa only [SpatialFlux.Periodic.raw,dif_neg hz,SpatialFlux.Periodic.subraw,M,D,shift,q,
        CriticalSmoothingTrace.periodicDirection] using eq
  have conv (z : FourierTrace.Lattice (n+2)) :
      SpatialFlux.Periodic.output n hom (shift u) (shift v) z =
        phase h (D.q z) • SpatialFlux.Periodic.output n hom u v z := by
    exact integral_phase Measure.count (SpatialFlux.Periodic.k n) q
      (fun x y => by simp [q,mul_sub]) h (raw u) (raw v) z.1
  apply eq_of_coefficients M (SpatialFlux.target n)
  filter_upwards [coefficients_translate M D (SpatialFlux.target n) (SpatialFlux.Periodic.B n hom u v) h,
    SpatialFlux.Periodic.coefficients_B n hom u v, SpatialFlux.Periodic.coefficients_B n hom (shift u) (shift v)]
    with ξ ha hb hc
  exact ha.trans ((congrArg (fun z => phase h (D.q ξ) • z) hb).trans ((conv ξ).symm.trans hc.symm))

#print axioms euclidean
#print axioms periodic

end
end AttackOnStokes.Bridges.CriticalFluxPhase
