import StrongMeasuremanPhysicalForce
import Spine.Bridges.ResponseCoordinates
import Spine.Bridges.StokesCausality

/-! Initial data at order one half and physical right-hand sides at order
minus one half in the homogeneous three-torus Stokes graph. -/

namespace StrongMeasureman.PhysicalData

open AttackOnStokes.Bridges SingularClosure MethbokeAddon.WeakFouriermanB MeasureTheory Set
open MethbokeAddon.EhrenfestObstruction
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev M := PhysicalChart.M

/-- The order-one-half coordinates of the original physical field. -/
def initial (v : Field) (hv : SmoothSigmaZero v) : StokesSpectrum.H M :=
  SpectralInterpolation.middle M (PhysicalChart.chart v hv)

/-- Decoding the initial data returns the actual cube-integral coefficients. -/
theorem initial_coefficients (v : Field) (hv : SmoothSigmaZero v)
    (k : FourierTrace.Lattice 3) :
    FourierTrace.coefficients M (1 / 2) (initial v hv) k =
      WithLp.toLp 2 (datumFourierCoeff v k.val) := by
  have hr := Measure.ae_count_iff.mp
    (SpectralInterpolation.read_middle M 0 (PhysicalChart.chart v hv)) k
  have he : FourierTrace.coefficients M 1 (PhysicalChart.chart v hv) k =
      SpatialFlux.Periodic.raw 1 true (PhysicalChart.chart v hv) k.val := by
    rw [SpatialFlux.Periodic.raw_sub]
    change _ = FourierTrace.coefficients M (SpatialFlux.alpha 1) _ _
    norm_num [SpatialFlux.alpha]
  rw [show FourierTrace.coefficients M (1 / 2) (initial v hv) k =
    FourierTrace.coefficients M 1 (PhysicalChart.chart v hv) k by
      simpa only [zero_add, initial] using hr, he]
  ext i
  exact PhysicalChart.raw_chart v hv k.val i

/-- Equality in the native half-order trace chart determines the entire original smooth field. -/
theorem eq_of_initial_eq {a b : Field} (ha : SmoothSigmaZero a) (hb : SmoothSigmaZero b)
    (h : initial a ha = initial b hb) : a = b := by
  apply datumFourierCoeff_injective_continuous_periodic a b ha.smooth.continuous hb.smooth.continuous
    ha.periodic hb.periodic
  funext k i
  by_cases hk : k = 0
  · subst k
    rw [smoothSigmaZero_fourier_meanZero ha i, smoothSigmaZero_fourier_meanZero hb i]
  · have eq := congrArg (fun q => FourierTrace.coefficients M (1 / 2) q ⟨k, hk⟩) h
    rw [initial_coefficients, initial_coefficients] at eq
    exact congrArg (fun z : FourierTrace.Velocity 3 => z i) eq

#print axioms eq_of_initial_eq

/-- Exact homogeneous half-order norm in the nonzero lattice counting measure. -/
theorem norm_initial_sq (v : Field) (hv : SmoothSigmaZero v) :
    ‖initial v hv‖ ^ 2 = ∫ k : FourierTrace.Lattice 3,
      M.m k ^ ((1 : ℝ) / 2) *
        ‖(WithLp.toLp 2 (datumFourierCoeff v k.val) : FourierTrace.Velocity 3)‖ ^ 2
          ∂Measure.count := by
  rw [FourierTrace.weighted_norm M (1 / 2) (initial v hv)]
  simp_rw [initial_coefficients]
  rfl

/-- Supply the physical signed forcing before viscosity normalization. -/
def windowData {T : ℝ} {ν : ℝ} (_hν : 0 < ν) (v : Field) (hv : SmoothSigmaZero v)
    (force : ℝ → StokesSpectrum.H M)
    (hf : MemLp force 2 (volume.restrict (Icc 0 T))) : GraphData.Data M T :=
  WithLp.toLp 2 (initial v hv, (Real.sqrt ν)⁻¹ • hf.toLp force)

/-- In particular, the graph's force coordinate is the signed physical force
divided by the square root of the viscosity. -/
theorem windowData_eq {T ν : ℝ} (hν : 0 < ν) (v : Field) (hv : SmoothSigmaZero v)
    (force : ℝ → StokesSpectrum.H M) (hf : MemLp force 2 (volume.restrict (Icc 0 T))) :
    windowData hν v hv force hf =
      WithLp.toLp 2 (initial v hv, (Real.sqrt ν)⁻¹ • hf.toLp force) := rfl

/-- The actual Stokes readout recovers both the original datum and the supplied
physical force, including its sign. -/
theorem stokes_readout {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (v : Field)
    (hv : SmoothSigmaZero v) (force : ℝ → StokesSpectrum.H M)
    (hf : MemLp force 2 (volume.restrict (Icc 0 T))) :
    StokesSpectrum.graphEquiv M false hT hν
      (GraphData.solve M false hT hν (windowData hν v hv force hf)) =
      (initial v hv, hf.toLp force) := by
  rw [GraphData.data_eq]
  change (initial v hv, Real.sqrt ν • ((Real.sqrt ν)⁻¹ • hf.toLp force)) = _
  rw [smul_inv_smul₀ (Real.sqrt_pos.mpr hν).ne']

/-- The continuous native Stokes evaluation at time zero is the order-one-half
chart of the original datum for any supplied finite-window force. -/
theorem trace_zero {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (v : Field)
    (hv : SmoothSigmaZero v) (force : ℝ → StokesSpectrum.H M)
    (hf : MemLp force 2 (volume.restrict (Icc 0 T))) :
    StokesEvaluation.trace (FourierTrace.scale M) hT
        (GraphData.solve M false hT hν (windowData hν v hv force hf)) 0 = initial v hv := by
  let x := GraphData.solve M false hT hν (windowData hν v hv force hf)
  have he : StokesEvaluation.trace (FourierTrace.scale M) hT x 0 = x.val.1 := by
    apply StokesCausality.injective_embedding M
    change (FourierTrace.scale M).embed (StokesEvaluation.trace (FourierTrace.scale M) hT x 0) =
      (FourierTrace.scale M).embed x.val.1
    simpa only [intervalIntegral.integral_same, add_zero] using
      StokesEvaluation.trace_primitive (FourierTrace.scale M) hT x 0 ⟨le_rfl, hT.le⟩
  exact he.trans (congrArg Prod.fst (stokes_readout hT hν v hv force hf))

/-- The weak derivative plus viscous diffusion equals the signed force as
an element of the original finite-window Bochner space. -/
theorem derivative_add_diffusion {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (v : Field)
    (hv : SmoothSigmaZero v) (force : ℝ → StokesSpectrum.H M)
    (hf : MemLp force 2 (volume.restrict (Icc 0 T))) :
    ResponseCoordinates.timeDerivative M false hT hν (windowData hν v hv force hf) +
      ResponseCoordinates.diffusion M false hT hν (windowData hν v hv force hf) =
        hf.toLp force := by
  exact (ResponseCoordinates.physical M false hT hν _).symm.trans
    (smul_inv_smul₀ (Real.sqrt_pos.mpr hν).ne' (hf.toLp force))

/-- The native graph norm records the physical force energy with factor 1/ν. -/
theorem norm_windowData_sq {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (v : Field)
    (hv : SmoothSigmaZero v) (force : ℝ → StokesSpectrum.H M)
    (hf : MemLp force 2 (volume.restrict (Icc 0 T))) :
    ‖windowData hν v hv force hf‖ ^ 2 = ‖initial v hv‖ ^ 2 + ‖hf.toLp force‖ ^ 2 / ν := by
  let x := GraphData.solve M false hT hν (windowData hν v hv force hf)
  rw [← GraphData.weighted M false hT hν]
  change ‖(StokesSpectrum.graphEquiv M false hT hν x).1‖ ^ 2 +
    ‖(StokesSpectrum.graphEquiv M false hT hν x).2‖ ^ 2 / ν = _
  rw [show StokesSpectrum.graphEquiv M false hT hν x =
      (initial v hv, hf.toLp force) from stokes_readout hT hν v hv force hf]

variable {ν : ℝ} {a : Field} {u : Velocity} {p : Pressure}

/-- Smoothness, solenoidality and vanishing mean of the orbit's own initial datum. -/
theorem smooth_initial (H : GlobalSmoothNSE ν a u p) : SmoothSigmaZero a := by
  rw [← H.initial]
  exact initial_front_smooth_slices ν 1 a u p (global_front H _) 0 ⟨le_rfl, zero_lt_one⟩

/-- The actual signed orbit forcing lies in each closed finite window. -/
theorem orbitForce_memLp (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) (T : ℝ) :
    MemLp (PhysicalForce.force H) 2 (volume.restrict (Icc 0 T)) :=
  (PhysicalForce.force_memLp_halfLine hν H).mono_measure
    (Measure.restrict_mono (fun _ hx => hx.1) le_rfl)

/-- Native graph data of the orbit on a finite window, including its original trace. -/
def orbitData (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) (T : ℝ) : GraphData.Data M T :=
  windowData hν a (smooth_initial H) (PhysicalForce.force H) (orbitForce_memLp hν H T)

/-- Solving the finite-window Stokes graph recovers the Fourier modes of the original
datum at zero and the negative Leray-projected convection of the actual orbit as
the physical drive almost everywhere. -/
theorem orbit_solution_readout {T : ℝ} (hT : 0 < T) (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    let x := GraphData.solve M false hT hν (orbitData hν H T)
    (∀ (k : FourierTrace.Lattice 3) (i : Fin 3),
      FourierTrace.coefficients M (1 / 2)
        (StokesEvaluation.trace (FourierTrace.scale M) hT x 0) k i = datumFourierCoeff a k.val i) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ (k : FourierTrace.Lattice 3) (i : Fin 3),
      FourierTrace.coefficients M (SpatialFlux.target 1)
        ((StokesSpectrum.graphEquiv M false hT hν x).2 t) k i =
        -coefficientLeray k.val (datumFourierCoeff (convection (u t)) k.val) i := by
  let hf := orbitForce_memLp hν H T
  let x := GraphData.solve M false hT hν (orbitData hν H T)
  constructor
  · intro k i
    change FourierTrace.coefficients M (1 / 2) (StokesEvaluation.trace (FourierTrace.scale M) hT x 0) k i = _
    have hz : StokesEvaluation.trace (FourierTrace.scale M) hT x 0 = initial a (smooth_initial H) :=
      trace_zero hT hν a (smooth_initial H) (PhysicalForce.force H) hf
    rw [hz, initial_coefficients]
  · have he : (StokesSpectrum.graphEquiv M false hT hν x).2 = hf.toLp (PhysicalForce.force H) :=
      congrArg Prod.snd (stokes_readout hT hν a (smooth_initial H) (PhysicalForce.force H) hf)
    have hae : ((StokesSpectrum.graphEquiv M false hT hν x).2 : ℝ → StokesSpectrum.H M)
        =ᵐ[volume.restrict (Icc 0 T)] PhysicalForce.force H := by
      rw [he]
      exact hf.coeFn_toLp
    filter_upwards [hae, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht htI
    intro k i
    change FourierTrace.coefficients M _ ((StokesSpectrum.graphEquiv M false hT hν x).2 t) k i = _
    rw [ht]
    exact PhysicalForce.coefficients_force H t htI.1 k i

/-- Each normalized second coordinate represents the same physical time function
with the Stokes viscosity scaling. -/
theorem orbitData_force_ae (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) (T : ℝ) :
    (⇑(orbitData hν H T).snd) =ᵐ[volume.restrict (Icc 0 T)]
      fun t => (Real.sqrt ν)⁻¹ • PhysicalForce.force H t := by
  let hf := orbitForce_memLp hν H T
  filter_upwards [Lp.coeFn_smul (Real.sqrt ν)⁻¹ (hf.toLp (PhysicalForce.force H)),
    hf.coeFn_toLp] with t hs ht
  change (((Real.sqrt ν)⁻¹ • hf.toLp (PhysicalForce.force H)) t) = _
  exact hs.trans (congrArg (fun z : StokesSpectrum.H M => (Real.sqrt ν)⁻¹ • z) ht)

/-- The first graph coordinate is literally the same datum at all horizons. -/
theorem orbitData_initial (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) (T : ℝ) :
    (orbitData hν H T).fst = initial a (smooth_initial H) := rfl

/-- Restricting to an earlier horizon preserves both native data coordinates. -/
theorem orbitData_coherent (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) {S T : ℝ}
    (hST : S ≤ T) : (orbitData hν H S).fst = (orbitData hν H T).fst ∧
      (⇑(orbitData hν H S).snd) =ᵐ[volume.restrict (Icc 0 S)] ⇑(orbitData hν H T).snd := by
  refine ⟨(orbitData_initial hν H S).trans (orbitData_initial hν H T).symm,
    (orbitData_force_ae hν H S).trans ?_⟩
  apply Filter.Eventually.filter_mono _ (orbitData_force_ae hν H T).symm
  exact ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hST) le_rfl)

/-- One half-line norm controls the actual graph energy on every positive window. -/
theorem orbitData_uniform_bound {T : ℝ} (hT : 0 < T) (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    ‖orbitData hν H T‖ ^ 2 ≤ ‖initial a (smooth_initial H)‖ ^ 2 +
      ‖(PhysicalForce.force_memLp_halfLine hν H).toLp (PhysicalForce.force H)‖ ^ 2 / ν := by
  rw [orbitData, norm_windowData_sq hT, Lp.norm_toLp, Lp.norm_toLp]
  apply add_le_add le_rfl
  apply div_le_div_of_nonneg_right _ hν.le
  apply pow_le_pow_left₀ ENNReal.toReal_nonneg _ 2
  exact ENNReal.toReal_mono (PhysicalForce.force_memLp_halfLine hν H).2.ne
    (eLpNorm_mono_measure _ (Measure.restrict_mono (fun _ hx => hx.1) le_rfl))

theorem prefix_smooth_initial {S : ℝ} (H : InitialClassicalFront ν S a u p)
    (hS : 0 < S) : SmoothSigmaZero a := by
  rw [← H.initial]
  exact initial_front_smooth_slices ν S a u p H 0 ⟨le_rfl, hS⟩

/-- Native finite-window data from a classical front before its terminal time. -/
def prefixData {S T : ℝ} (hν : 0 < ν) (H : InitialClassicalFront ν S a u p)
    (hT : 0 < T) (hTS : T < S) : GraphData.Data M T :=
  windowData hν a (prefix_smooth_initial H (hT.trans hTS)) (PhysicalForce.prefixForce H hT.le hTS)
    (PhysicalForce.prefixForce_memLp H hT.le hTS)

/-- The Stokes graph recovers the original trace and the signed physical force on
this prefix of a classical solution without any global-existence hypothesis. -/
theorem prefix_readout {S T : ℝ} (hν : 0 < ν) (H : InitialClassicalFront ν S a u p)
    (hT : 0 < T) (hTS : T < S) :
    StokesSpectrum.graphEquiv M false hT hν (GraphData.solve M false hT hν (prefixData hν H hT hTS)) =
      (initial a (prefix_smooth_initial H (hT.trans hTS)),
        (PhysicalForce.prefixForce_memLp H hT.le hTS).toLp (PhysicalForce.prefixForce H hT.le hTS)) :=
  stokes_readout hT hν a _ _ _

/-- The window constructed from the restricted classical front is the same normalized
graph datum as the restriction of the global physical orbit. -/
theorem prefixData_eq_orbitData {ν T : ℝ} {a : Field} {u : Velocity} {p : Pressure}
    (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) (hT : 0 < T) :
    windowData hν a (smooth_initial H) (PhysicalForce.prefixForce (global_front H (T+1)) hT.le (lt_add_one T))
      (PhysicalForce.prefixForce_memLp (global_front H (T+1)) hT.le (lt_add_one T)) = orbitData hν H T := by
  let G := global_front H (T+1)
  let F := PhysicalForce.prefixForce G hT.le (lt_add_one T)
  let hf := PhysicalForce.prefixForce_memLp G hT.le (lt_add_one T)
  let hg := orbitForce_memLp hν H T
  have he : hf.toLp F = hg.toLp (PhysicalForce.force H) := by
    apply Lp.ext
    apply hf.coeFn_toLp.trans
    apply Filter.EventuallyEq.trans _ hg.coeFn_toLp.symm
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
    exact PhysicalForce.prefixForce_global H hT.le (lt_add_one T) t ht
  change WithLp.toLp 2 (initial a _, (Real.sqrt ν)⁻¹ • hf.toLp F) =
    WithLp.toLp 2 (initial a _, (Real.sqrt ν)⁻¹ • hg.toLp (PhysicalForce.force H))
  rw [he]

#print axioms prefixData_eq_orbitData
#print axioms orbitData_coherent
#print axioms orbitData_uniform_bound
#print axioms prefix_readout
#print axioms norm_windowData_sq
#print axioms orbit_solution_readout
#print axioms initial_coefficients
#print axioms norm_initial_sq
#print axioms stokes_readout
#print axioms trace_zero
#print axioms derivative_add_diffusion

end
end StrongMeasureman.PhysicalData
