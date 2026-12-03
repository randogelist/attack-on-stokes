import StrongMeasuremanPhysicalChart
import StrongMeasuremanPhysicalConvolution
import StrongMeasuremanDecay
import MethbokeAddon.EhrenfestObstruction.ReferenceCoefficientEvolution
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The normalized order-minus-one-half forcing of the original smooth torus orbit. -/
namespace StrongMeasureman.PhysicalForce
open AttackOnStokes.Bridges SingularClosure MethbokeAddon.WeakFouriermanB
open MethbokeAddon.EhrenfestObstruction Set Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section
abbrev M := FourierTrace.periodic 3 true
abbrev Chart := FluxChart.H M

/-- Counting-measure L² convergence controls each individual frequency. -/
theorem continuous_eval (k : FourierTrace.Lattice 3) :
    Continuous (fun x : FourierTrace.Field M => x k) := by
  apply continuous_iff_seqContinuous.mpr
  intro xs x hx
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨ms, _, hm⟩ := (tendstoInMeasure_of_tendsto_Lp (hx.comp hn)).exists_seq_tendsto_ae
  exact ⟨ms, Measure.ae_count_iff.mp hm k⟩

private def code (x : Chart) (k : FourierTrace.Lattice 3) (i : Fin 3) : ℂ := x.val k i

private theorem code_continuous : Continuous code := by
  apply continuous_pi
  intro k
  apply continuous_pi
  intro i
  exact (PiLp.continuous_apply 2 _ i).comp ((continuous_eval k).comp continuous_subtype_val)

private theorem code_injective : Function.Injective code := by
  intro x y he
  apply Subtype.ext
  apply Lp.ext
  apply Measure.ae_count_iff.mpr
  intro k
  ext i
  exact congrFun (congrFun he k) i

variable {ν : ℝ} {a : Field} {u : Velocity} {p : Pressure}

/-- The original orbit at nonnegative time, extended by its initial value to negative time. -/
def orbit (H : GlobalSmoothNSE ν a u p) (t : ℝ) : Chart :=
  PhysicalChart.chart (u (max t 0))
    (initial_front_smooth_slices ν (max t 0+1) a u p (global_front H _) _ ⟨le_max_right _ _, by linarith⟩)

private theorem continuous_coeff (H : GlobalSmoothNSE ν a u p) (k : Frequency) (i : Fin 3) :
    Continuous (fun t : ℝ => datumFourierCoeff (u (max t 0)) k i) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let T := max t 0+1
  have hc := initial_front_datumFourierCoeff_continuousOn_Icc ν (T+1) a u p (global_front H _)
    k i T (by linarith)
  have cut : Continuous (fun s : ℝ => max s 0) := continuous_id.max continuous_const
  have ht : max t 0 < T := by dsimp [T]; linarith
  apply (hc _ ⟨le_max_right _ _, ht.le⟩).tendsto.comp
  apply tendsto_nhdsWithin_iff.mpr ⟨cut.continuousAt, ?_⟩
  filter_upwards [cut.continuousAt.eventually (gt_mem_nhds ht)] with s hs
  exact ⟨le_max_right _ _, hs.le⟩

private theorem chart_stronglyMeasurable (v : ℝ → Field) (hv : ∀ t, SmoothSigmaZero (v t))
    (hc : ∀ k i, Measurable (fun t => datumFourierCoeff (v t) k i)) :
    StronglyMeasurable (fun t => PhysicalChart.chart (v t) (hv t)) := by
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology (FourierTrace.Field M) := by
    change SecondCountableTopology (Lp (FourierTrace.Velocity 3) 2 (Measure.count : Measure (FourierTrace.Lattice 3)))
    infer_instance
  let : SecondCountableTopology Chart := inferInstanceAs (SecondCountableTopology ↥(FourierTrace.solenoidal M))
  let : MeasurableSpace Chart := borel Chart
  let : BorelSpace Chart := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply (code_continuous.measurable.measurableEmbedding code_injective).measurable_comp_iff.mp
  apply measurable_pi_lambda
  intro k
  apply measurable_pi_lambda
  intro i
  have he (t : ℝ) : code (PhysicalChart.chart (v t) (hv t)) k i =
      ((M.m k ^ ((1 : ℝ)/2) : ℝ) : ℂ) * datumFourierCoeff (v t) k.val i := by
    change (PhysicalChart.chart _ _).val k i = _
    rw [PhysicalChart.weighted_chart_apply]
    rfl
  change Measurable (fun t => code (PhysicalChart.chart (v t) (hv t)) k i)
  simp_rw [he]
  exact measurable_const.mul (hc k.val i)

theorem orbit_stronglyMeasurable (H : GlobalSmoothNSE ν a u p) : StronglyMeasurable (orbit H) :=
  chart_stronglyMeasurable _ _ (fun k i => (continuous_coeff H k i).measurable)

/-- The order-minus-one-half forcing chart of the physical convection at one time. -/
def forceAt (v : Field) (hv : SmoothSigmaZero v) : Chart :=
  -(SpatialFlux.Periodic.B 1 true (PhysicalChart.chart v hv) (PhysicalChart.chart v hv))

/-- The sign, pressure projection and spatial normalization of the actual graph force. -/
theorem coefficients_forceAt (v : Field) (hv : SmoothSigmaZero v) (k : FourierTrace.Lattice 3)
    (i : Fin 3) : FourierTrace.coefficients M (SpatialFlux.target 1) (forceAt v hv) k i =
      -coefficientLeray k.val (datumFourierCoeff (convection v) k.val) i := by
  let c : TorusSobolev 0 := ⟨datumFourierCoeff v, SMOOTH_DATUM_MEM_TORUS_SOBOLEV _ v hv.smooth hv.periodic⟩
  let q := PhysicalChart.chart v hv
  let b := SpatialFlux.Periodic.B 1 true q q
  have raw (z : Frequency) : SpatialFlux.Periodic.raw 1 true q z = PhysicalConvolution.velocity c.val z := by
    ext j
    exact PhysicalChart.raw_chart v hv z j
  have eq := PhysicalConvolution.periodic_B_convection true q c raw
    (fun s => SMOOTH_DATUM_MEM_TORUS_SOBOLEV s v hv.smooth hv.periodic)
    (datumFourierCoeff_reality v) (smoothSigmaZero_fourier_solenoidal hv) k i
  change FourierTrace.coefficients M (SpatialFlux.target 1) b k i =
    coefficientLeray k.val (datumFourierCoeff (convection (smoothFourierSynthesis (datumFourierCoeff v))) k.val) i at eq
  rw [smoothFourierSynthesis_datum_eq v hv.smooth hv.periodic] at eq
  have hn := Measure.ae_count_iff.mp (Lp.coeFn_neg b.val) k
  change (M.m k ^ (-(SpatialFlux.target 1)/2) • (-b.val) k) i = _
  rw [hn]
  change (M.m k ^ (-(SpatialFlux.target 1)/2) • -(b.val k)) i = _
  rw [smul_neg]
  exact congrArg Neg.neg eq

private def clip (T t : ℝ) : ℝ := max 0 (min t T)

private theorem clip_mem {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : clip T t ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

private theorem clip_self {T t : ℝ} (ht : t ∈ Icc 0 T) : clip T t = t := by
  rw [clip, min_eq_left ht.2, max_eq_right ht.1]

/-- Force path on a closed prefix of an initial classical front; use endpoint values outside the window. -/
def prefixForce {S T : ℝ} (H : InitialClassicalFront ν S a u p)
    (hT : 0 ≤ T) (hTS : T < S) (t : ℝ) : Chart :=
  forceAt (u (clip T t)) (initial_front_smooth_slices ν S a u p H (clip T t)
    ⟨(clip_mem hT t).1, (clip_mem hT t).2.trans_lt hTS⟩)

/-- Inside its closed window the force uses the supplied front's actual velocity at that time. -/
theorem prefixForce_on {S T : ℝ} (H : InitialClassicalFront ν S a u p)
    (hT : 0 ≤ T) (hTS : T < S) (t : ℝ) (ht : t ∈ Icc 0 T) :
    prefixForce H hT hTS t = forceAt (u t)
      (initial_front_smooth_slices ν S a u p H t ⟨ht.1, ht.2.trans_lt hTS⟩) := by
  simp only [prefixForce, clip_self ht]

theorem coefficients_prefixForce {S T : ℝ} (H : InitialClassicalFront ν S a u p)
    (hT : 0 ≤ T) (hTS : T < S) (t : ℝ) (ht : t ∈ Icc 0 T) (k : FourierTrace.Lattice 3)
    (i : Fin 3) : FourierTrace.coefficients M (SpatialFlux.target 1)
      (prefixForce H hT hTS t) k i =
        -coefficientLeray k.val (datumFourierCoeff (convection (u t)) k.val) i := by
  rw [prefixForce, coefficients_forceAt, clip_self ht]

private theorem nonlinear_measurable (q : ℝ → Chart) (hq : StronglyMeasurable q) :
    StronglyMeasurable (fun t => -(SpatialFlux.Periodic.B 1 true (q t) (q t))) := by
  let B : Chart →L[ℝ] Chart →L[ℝ] Chart := SpatialFlux.Periodic.B 1 true
  have hc : Continuous (fun z : Chart × Chart => B z.1 z.2) := by fun_prop
  exact (hc.comp_stronglyMeasurable (hq.prodMk hq)).neg

theorem prefixForce_memLp {S T : ℝ} (H : InitialClassicalFront ν S a u p)
    (hT : 0 ≤ T) (hTS : T < S) : MemLp (prefixForce H hT hTS) 2 (volume.restrict (Icc 0 T)) := by
  let hs (t : ℝ) := initial_front_smooth_slices ν S a u p H (clip T t)
    ⟨(clip_mem hT t).1, (clip_mem hT t).2.trans_lt hTS⟩
  let q (t : ℝ) := PhysicalChart.chart _ (hs t)
  have hc (k : Frequency) (i : Fin 3) : Measurable (fun t => datumFourierCoeff (u (clip T t)) k i) := by
    have ht : Continuous (clip T) := (continuous_const.max (continuous_id.min continuous_const))
    apply Continuous.measurable
    exact (initial_front_datumFourierCoeff_continuousOn_Icc ν S a u p H k i T hTS).comp_continuous
      ht (clip_mem hT)
  have hm := nonlinear_measurable q (chart_stronglyMeasurable _ hs hc)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  let C := Real.sqrt (FluxEnergy.periodic 1 true).choose.toReal
  have hd := (initial_front_enstrophy_scalar_continuity ν S a u p H T hTS).1
  apply (((hd.pow 2).integrableOn_Icc).const_mul (C ^ 2)).mono' (hm.norm.pow 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
  have hn : ‖q t‖^2 = physicalDissipation (u t) := by
    change ‖PhysicalChart.chart _ _‖ ^ 2 = _
    rw [PhysicalChart.norm_chart_sq, clip_self ht]
  have hb : ‖-(SpatialFlux.Periodic.B 1 true (q t) (q t))‖ ≤ C * ‖q t‖^2 := by
    rw [norm_neg, pow_two, ← mul_assoc]
    exact SpatialFlux.Periodic.norm_B 1 true (q t) (q t)
  change ‖‖-(SpatialFlux.Periodic.B 1 true (q t) (q t))‖ ^ 2‖ ≤ C ^ 2 * physicalDissipation (u t) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hn, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

/-- Signed nonlinear forcing in the native normalized spatial chart. -/
def force (H : GlobalSmoothNSE ν a u p) (t : ℝ) : Chart :=
  -(SpatialFlux.Periodic.B 1 true (orbit H t) (orbit H t))

theorem force_stronglyMeasurable (H : GlobalSmoothNSE ν a u p) : StronglyMeasurable (force H) :=
  nonlinear_measurable _ (orbit_stronglyMeasurable H)

theorem force_memLp (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    MemLp (force H) 2 (volume.restrict (Ioi 0)) := by
  apply (memLp_two_iff_integrable_sq_norm (force_stronglyMeasurable H).aestronglyMeasurable).mpr
  let C := Real.sqrt (FluxEnergy.periodic 1 true).choose.toReal
  apply ((torus_global_quartic_action hν H).const_mul (C^2)).mono'
    ((force_stronglyMeasurable H).norm.pow 2).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  have h := SpatialFlux.Periodic.norm_B 1 true (orbit H t) (orbit H t)
  have hn : ‖orbit H t‖^2 = physicalDissipation (u t) := by
    change ‖PhysicalChart.chart _ _‖ ^ 2 = _
    rw [PhysicalChart.norm_chart_sq, max_eq_left ht.le]
  have hb : ‖force H t‖ ≤ C * ‖orbit H t‖^2 := by
    rw [force, norm_neg, pow_two, ← mul_assoc]
    exact h
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← hn, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

/-- Restricting the global solution to a front preserves its actual forcing on the closed prefix. -/
theorem prefixForce_global {S T : ℝ} (H : GlobalSmoothNSE ν a u p) (hT : 0 ≤ T)
    (hTS : T < S) (t : ℝ) (ht : t ∈ Icc 0 T) :
    prefixForce (global_front H S) hT hTS t = force H t := by
  change forceAt (u (clip T t)) _ = forceAt (u (max t 0)) _
  simp only [clip_self ht, max_eq_left ht.1]

theorem coefficients_force (H : GlobalSmoothNSE ν a u p) (t : ℝ) (ht : 0 ≤ t)
    (k : FourierTrace.Lattice 3) (i : Fin 3) :
    FourierTrace.coefficients M (SpatialFlux.target 1) (force H t) k i =
      -coefficientLeray k.val (datumFourierCoeff (convection (u t)) k.val) i := by
  change FourierTrace.coefficients M _ (forceAt (u (max t 0)) _) k i = _
  rw [coefficients_forceAt, max_eq_left ht]

/-- A single Bochner class over the entire physical half-line. -/
theorem force_memLp_halfLine (hν : 0 < ν) (H : GlobalSmoothNSE ν a u p) :
    MemLp (force H) 2 (volume.restrict (Ici 0)) := by
  rw [← Measure.restrict_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ)) (a := 0))]
  exact force_memLp hν H

#print axioms prefixForce_memLp
#print axioms coefficients_prefixForce
#print axioms coefficients_force
#print axioms force_memLp_halfLine
#print axioms orbit_stronglyMeasurable
#print axioms force_memLp
end
end StrongMeasureman.PhysicalForce
