import StrongMeasuremanPhysicalForce
import MethbokeAddon.FDSN.ForcedFourierEvolution
import MethbokeAddon.WeakFouriermanB.PhysicalEnstrophyEvolution

/-! The Fourier coefficients of an unforced classical front satisfy the signed
periodic chart equation and its Duhamel formula strictly before the front ends. -/

namespace StrongMeasureman.PhysicalEvolution

open AttackOnStokes.Bridges SingularClosure MethbokeAddon.WeakFouriermanB
open MethbokeAddon.EhrenfestObstruction MeasureTheory Set
open scoped Interval Topology

noncomputable section

variable {ν S : ℝ} {a : Field} {u : SingularClosure.Velocity} {p : Pressure}

/-- The signed forcing coefficient in the homogeneous three-torus chart. -/
def signedCoeff (q : FluxChart.H PhysicalChart.M) (k : FourierTrace.Lattice 3) (i : Fin 3) : ℂ :=
  -FourierTrace.coefficients PhysicalChart.M (SpatialFlux.target 1)
    (SpatialFlux.Periodic.B 1 true q q) k i

/-- Decoding the negative chart force gives the same signed mode. -/
theorem coefficients_neg_B (q : FluxChart.H PhysicalChart.M) (k : FourierTrace.Lattice 3) (i : Fin 3) :
    FourierTrace.coefficients PhysicalChart.M (SpatialFlux.target 1)
      (-(SpatialFlux.Periodic.B 1 true q q)) k i = signedCoeff q k i := by
  have hh := Measure.ae_count_iff.mp
    (FluxNorm.raw_smul PhysicalChart.M (SpatialFlux.target 1) (-1) (SpatialFlux.Periodic.B 1 true q q)) k
  simpa only [neg_one_smul, Pi.neg_apply, PiLp.neg_apply, signedCoeff] using congrArg (fun z : FourierTrace.Velocity 3 => z i) hh

/-- Literal coefficient of the physical projected nonlinear forcing. -/
def physicalCoeff (v : Field) (k : FourierTrace.Lattice 3) (i : Fin 3) : ℂ :=
  -coefficientLeray k.val (datumFourierCoeff (convection v) k.val) i

theorem signedCoeff_chart (v : Field) (hv : SmoothSigmaZero v) (k : FourierTrace.Lattice 3)
    (i : Fin 3) : signedCoeff (PhysicalChart.chart v hv) k i = physicalCoeff v k i := by
  exact (coefficients_neg_B (PhysicalChart.chart v hv) k i).symm.trans
    (PhysicalForce.coefficients_forceAt v hv k i)

/-- The dissipative frequency in the physical Fourier equation equals the actual Stokes eigenvalue. -/
theorem laplacianFrequency_eq (k : FourierTrace.Lattice 3) :
    laplacianFrequency k.val = FourierTrace.latticeEigen k := by
  simp only [laplacianFrequency, galerkinFreqSq, FourierTrace.latticeEigen, Int.cast_sum, Int.cast_pow]
  ring

private theorem unforced (H : InitialClassicalFront ν S a u p) :
    MethbokeAddon.FDSN.PreterminalNSE ν S u p 0 where
  velocity_smooth := H.velocity_smooth
  pressure_smooth := H.pressure_smooth
  velocity_periodic := H.velocity_periodic
  pressure_periodic := H.pressure_periodic
  divergence_free := H.divergence_free
  equation t ht x := by simpa using H.equation t ht x

private theorem physical_derivative (H : InitialClassicalFront ν S a u p) (t : ℝ)
    (ht : t ∈ Ioo (0 : ℝ) S) (k : FourierTrace.Lattice 3) (i : Fin 3) :
    HasDerivAt (fun r => datumFourierCoeff (u r) k.val i)
      (-((ν * FourierTrace.latticeEigen k : ℝ) : ℂ) * datumFourierCoeff (u t) k.val i +
        physicalCoeff (u t) k i) t := by
  have hd := (unforced H).projected_fourier_hasDerivAt t ht continuous_const k.val i
  have hz : datumFourierCoeff ((0 : SingularClosure.Velocity) t) = 0 := by
    funext j l
    simp [datumFourierCoeff, datumFourierIntegrand]
  rw [hz, Pi.zero_apply, coefficientLeray_zero, Pi.zero_apply, add_zero,
    ← (unforced H).convection_coeff t ht, laplacianFrequency_eq] at hd
  simpa only [physicalCoeff, sub_eq_add_neg] using hd

/-- The actual smooth coefficient curve satisfies the ODE driven by the decoded
signed quadratic forcing of the chart element of that same slice. -/
theorem chart_hasDerivAt (H : InitialClassicalFront ν S a u p) (t : ℝ)
    (ht : t ∈ Ioo (0 : ℝ) S) (k : FourierTrace.Lattice 3) (i : Fin 3) :
    HasDerivAt (fun r => datumFourierCoeff (u r) k.val i)
      (-((ν * FourierTrace.latticeEigen k : ℝ) : ℂ) * datumFourierCoeff (u t) k.val i +
        signedCoeff (PhysicalChart.chart (u t)
          (initial_front_smooth_slices ν S a u p H t ⟨ht.1.le,ht.2⟩)) k i) t := by
  rw [signedCoeff_chart]
  exact physical_derivative H t ht k i

private theorem forcing_cont (H : InitialClassicalFront ν S a u p) (T : ℝ) (hTS : T < S)
    (k : FourierTrace.Lattice 3) (i : Fin 3) :
    ContinuousOn (fun r => physicalCoeff (u r) k i) (Icc 0 T) := by
  have hb (j : Fin 3) : ContinuousOn (fun r => datumFourierCoeff (convection (u r)) k.val j) (Icc 0 T) := by
    apply initial_complex_cube_integral_continuousOn_Icc S _ _ T hTS
    exact datumFourierIntegrand_continuousOn_spacetime (fun r => convection (u r)) (initialFrontSpacetime S)
      (initial_convection_continuousOn u S H.velocity_smooth) k.val j
  simp only [physicalCoeff, coefficientLeray, if_neg k.property]
  apply ContinuousOn.neg
  apply (hb i).sub
  apply ContinuousOn.div_const
  apply continuousOn_const.mul
  exact continuousOn_finsetSum _ (fun j _ => continuousOn_const.mul (hb j))

/-- The heat contribution uses the supplied physical initial datum. The
integral runs over the same front and retains its exact projected force. -/
theorem duhamel (H : InitialClassicalFront ν S a u p) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) S)
    (k : FourierTrace.Lattice 3) (i : Fin 3) :
    datumFourierCoeff (u t) k.val i =
      Real.exp (-(ν * FourierTrace.latticeEigen k) * t) • datumFourierCoeff a k.val i +
      ∫ r in 0..t, Real.exp (-(ν * FourierTrace.latticeEigen k) * (t-r)) •
        physicalCoeff (u r) k i := by
  let rate := ν * FourierTrace.latticeEigen k
  let w := fun r : ℝ => Real.exp (-rate * (t-r))
  let v := fun r : ℝ => datumFourierCoeff (u r) k.val i
  let f := fun r : ℝ => physicalCoeff (u r) k i
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hv := initial_front_datumFourierCoeff_continuousOn_Icc ν S a u p H k.val i t ht.2
  have hder (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) t) :
      HasDerivAt (fun s => w s • v s) (w r • f r) r := by
    have hex : HasDerivAt w (w r * rate) r := by
      simpa [w] using ((((hasDerivAt_id r).const_sub t).const_mul (-rate)).exp)
    have hvel := physical_derivative H r ⟨hr.1,hr.2.trans ht.2⟩ k i
    have hvel' : HasDerivAt v (-(rate : ℂ) * v r + f r) r := hvel
    have hh := hex.smul hvel'
    have hc : w r • (-(rate : ℂ) * v r + f r) + (w r * rate) • v r = w r • f r := by
      simp only [Complex.real_smul, Complex.ofReal_mul]
      ring
    rw [hc] at hh
    exact hh
  have hint : IntervalIntegrable (fun r => w r • f r) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hw.continuousOn.smul (forcing_cont H t ht.2 k i)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hw.continuousOn.smul hv) hder hint
  change _ = w t • v t - w 0 • v 0 at he
  have hw0 : w 0 = Real.exp (-rate * t) := by simp [w]
  have hwt : w t = 1 := by simp [w]
  rw [hwt, one_smul, hw0] at he
  change v t = Real.exp (-rate*t) • datumFourierCoeff a k.val i + _
  rw [← H.initial]
  change v t = Real.exp (-rate * t) • v 0 + ∫ r in 0..t, w r • f r
  rw [he]
  abel

/-- Integrating any representative of the signed graph forcing gives the same
modewise evolution. Its values on time-null sets play no role. -/
theorem duhamel_of_ae_coeff (H : InitialClassicalFront ν S a u p)
    (t : ℝ) (ht : t ∈ Ico (0 : ℝ) S) (k : FourierTrace.Lattice 3) (i : Fin 3)
    (f : ℝ → ℂ) (hf : f =ᵐ[volume.restrict (Ioc 0 t)] fun r => physicalCoeff (u r) k i) :
    datumFourierCoeff (u t) k.val i =
      Real.exp (-(ν * FourierTrace.latticeEigen k) * t) • datumFourierCoeff a k.val i +
      ∫ r in 0..t, Real.exp (-(ν * FourierTrace.latticeEigen k) * (t-r)) • f r := by
  rw [duhamel H t ht k i]
  apply congrArg (fun z : ℂ => Real.exp (-(ν * FourierTrace.latticeEigen k) * t) • datumFourierCoeff a k.val i + z)
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le ht.1]
  filter_upwards [hf] with r hr
  rw [hr]

/-- The order-one chart of the very same time slice inside the supplied front. -/
def frontChart (H : InitialClassicalFront ν S a u p) (r : ℝ) : FluxChart.H PhysicalChart.M :=
  if hr : r ∈ Ico (0 : ℝ) S then
    PhysicalChart.chart (u r) (initial_front_smooth_slices ν S a u p H r hr)
  else 0

/-- Literal finite-window Duhamel readout with the signed periodic chart force,
including the heat evolution of the actual initial field. -/
theorem duhamel_chart (H : InitialClassicalFront ν S a u p) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) S)
    (k : FourierTrace.Lattice 3) (i : Fin 3) :
    datumFourierCoeff (u t) k.val i =
      Real.exp (-(ν * FourierTrace.latticeEigen k) * t) • datumFourierCoeff a k.val i +
      ∫ r in 0..t, Real.exp (-(ν * FourierTrace.latticeEigen k) * (t-r)) •
        signedCoeff (frontChart H r) k i := by
  apply duhamel_of_ae_coeff H t ht k i
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
  have hrS : r ∈ Ico (0 : ℝ) S := ⟨hr.1.le, hr.2.trans_lt ht.2⟩
  simp only [frontChart, dif_pos hrS, signedCoeff_chart]

#print axioms duhamel_chart
#print axioms chart_hasDerivAt
#print axioms duhamel
end
end StrongMeasureman.PhysicalEvolution
