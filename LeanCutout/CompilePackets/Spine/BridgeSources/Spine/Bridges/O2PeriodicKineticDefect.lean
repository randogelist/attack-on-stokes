import Spine.Bridges.O2PeriodicCappedEnergyCore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# O2: native weighted kinetic defect

The later-energy inequality is tested against the derivative of a
nonnegative increasing polynomial time weight. Instead of assuming an
absolutely continuous kinetic energy, use the absolutely continuous
backward energy envelope obtained from the integrable physical
dissipation. The actual kinetic trace at the right endpoint is retained.

This proves the sign of the defect used by the capped-energy route,
at candidate source level. It does not assert a full kinetic energy
equality, high-dimensional critical integrability or depletion.
No native compiler or certification receipt is claimed.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicKineticDefect

open MeasureTheory Set Filter
open scoped ENNReal Interval BigOperators InnerProductSpace ContDiff Topology
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicKineticCalibration O2PeriodicLateWindow O2PeriodicWindowBalance

noncomputable section

def weight (q : ℕ) (S t : ℝ) : ℝ := momentWeight q 1 (t-S)
def rate (q : ℕ) (S t : ℝ) : ℝ := momentRate q 1 (t-S)

theorem weight_left (q : ℕ) (S : ℝ) : weight q S S=0 := by
  simp [weight,momentWeight]

theorem weight_right (q : ℕ) (S : ℝ) : weight q S (S+1)=1 := by
  simp [weight,momentWeight]

theorem rate_nonneg (q : ℕ) {S t : ℝ} (ht : S ≤ t) :
    0 ≤ rate q S t := by
  unfold rate momentRate
  exact div_nonneg
    (mul_nonneg (by positivity) (pow_nonneg (div_nonneg (sub_nonneg.mpr ht) zero_le_one) _))
    zero_le_one

/-- Abstract weighted later-energy inequality. Only the dissipation
primitive, not the energy function, is differentiated. -/
theorem weighted_later_energy (q : ℕ) (S ν : ℝ) (e g : ℝ → ℝ)
    (he : IntegrableOn e (window S))
    (hg : IntegrableOn g (window S))
    (later : ∀ᵐ t ∂volume.restrict (window S),
      e (S+1)+2*ν*(∫ r in Icc t (S+1),g r) ≤ e t) :
    e (S+1)+2*ν*(∫ t in window S,weight q S t*g t) ≤
      ∫ t in window S,rate q S t*e t := by
  have hs : S ≤ S+1 := by linarith
  have hgi : IntervalIntegrable g volume S (S+1) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).2 hg
  let J (t : ℝ) := ∫ r in S..t,g r
  let C := e (S+1)+2*ν*J (S+1)
  let L (t : ℝ) := C-2*ν*J t
  have hJ : AbsolutelyContinuousOnInterval J S (S+1) := StokesBand.ac_integral hgi
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) S (S+1) :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval
  have hνc : AbsolutelyContinuousOnInterval (fun _ : ℝ => 2*ν) S (S+1) :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval
  have hL : AbsolutelyContinuousOnInterval L S (S+1) :=
    hC.sub (StokesBand.ac_bilinear (ContinuousLinearMap.mul ℝ ℝ) hνc hJ)
  have hcL : ContinuousOn L (Icc S (S+1)) := by
    simpa only [uIcc_of_le hs] using hL.continuousOn
  have hrepr (t : ℝ) (ht : t ∈ window S) :
      L t=e (S+1)+2*ν*(∫ r in Icc t (S+1),g r) := by
    have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      (hg.mono_set (Icc_subset_Icc_right ht.2))
    have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).2
      (hg.mono_set (Icc_subset_Icc_left ht.1))
    have h := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [intervalIntegral.integral_of_le ht.2,← integral_Icc_eq_integral_Ioc] at h
    change J t+(∫ r in Icc t (S+1),g r)=J (S+1) at h
    have H := congrArg (fun x : ℝ => (2*ν)*x) h
    dsimp only [L,C]
    linarith only [H]
  have hLe : ∀ᵐ t ∂volume.restrict (window S), L t ≤ e t := by
    filter_upwards [later,ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht htI
    rw [hrepr t htI]
    exact ht
  have hw : ContDiff ℝ 1 (weight q S) := by
    unfold weight momentWeight
    fun_prop
  have hprod : AbsolutelyContinuousOnInterval (fun t => weight q S t*L t) S (S+1) :=
    StokesBand.ac_bilinear (ContinuousLinearMap.mul ℝ ℝ)
      hw.contDiffOn.absolutelyContinuousOnInterval hL
  have hwc : Continuous (weight q S) := weight_continuous q S
  have hrc : Continuous (rate q S) := rate_continuous q S
  have hrateL : IntegrableOn (fun t => rate q S t*L t) (window S) :=
    (hrc.continuousOn.mul hcL).integrableOn_Icc
  have hrateE : IntegrableOn (fun t => rate q S t*e t) (window S) := by
    have H := (intervalIntegrable_iff_integrableOn_Icc_of_le hs).2 he
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs).1
      (H.continuousOn_mul hrc.continuousOn)
  have hweightG : IntegrableOn (fun t => weight q S t*g t) (window S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).1
      (hgi.continuousOn_mul hwc.continuousOn)
  have hder :
      (∫ t in S..S+1,deriv (fun r => weight q S r*L r) t) =
        ∫ t in S..S+1,rate q S t*L t-2*ν*(weight q S t*g t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hgi.ae_hasDerivAt_integral] with t ht hmem
    have hti : t ∈ uIcc S (S+1) := uIoc_subset_uIcc hmem
    have hJt : HasDerivAt J (g t) t := ht hti S left_mem_uIcc
    have hLt : HasDerivAt L (-(2*ν*g t)) t := by
      exact ((hasDerivAt_const t C).sub (hJt.const_mul (2*ν))).congr_deriv (by ring)
    have hwt : HasDerivAt (weight q S) (rate q S t) t := weight_derivative q S t
    rw [(hwt.mul hLt).deriv]
    ring
  have hFTC := hprod.integral_deriv_eq_sub
  rw [hder,weight_left,weight_right,zero_mul,one_mul,sub_zero] at hFTC
  have hLend : L (S+1)=e (S+1) := by dsimp [L,C]; ring
  rw [hLend,intervalIntegral.integral_of_le hs,← integral_Icc_eq_integral_Ioc] at hFTC
  change (∫ t in window S,rate q S t*L t-2*ν*(weight q S t*g t))=e (S+1) at hFTC
  rw [integral_sub hrateL (hweightG.const_mul (2*ν)),integral_const_mul] at hFTC
  have hmono := integral_mono_ae hrateL hrateE (show
      ∀ᵐ t ∂volume.restrict (window S), rate q S t*L t ≤ rate q S t*e t from by
    filter_upwards [hLe,ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht htI
    exact mul_le_mul_of_nonneg_left ht (rate_nonneg q htI.1))
  linarith only [hFTC,hmono]

-- Use the very same normalized Haar measure as the Fourier definition.
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
private instance torusFinite (d : ℕ) : IsFiniteMeasure (periodic d).μ := by
  change IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin d)))
  infer_instance

/-- The actual L² kinetic energy is measurable in time: read it from
the jointly a.e.-measurable original physical raw velocity by Fubini. -/
theorem kinetic_time_measurable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) :
    AEStronglyMeasurable (fun t => ‖p.1 t‖^2)
      (volume.restrict (Ici (0:ℝ))) := by
  have H := (p.2.measurableRaw.norm.pow 2).integral_prod_right'
  apply H.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))]
    with t ht
  rw [norm_sq_physical]
  apply integral_congr_ae
  filter_upwards [p.2.represents t ht] with x hx
  change ‖p.2.raw t x‖^2=‖p.1 t x‖^2
  rw [hx]

theorem kinetic_integrable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun t => ‖p.1 t‖^2) (window S) := by
  have sub : window S ⊆ Ici (0:ℝ) := fun _ h => hS.trans h.1
  have hm := (kinetic_time_measurable p).mono_measure (Measure.restrict_mono sub le_rfl)
  have h : IntegrableOn (fun _ : ℝ => ‖a‖^2) (window S) := by
    unfold window
    exact integrableOn_const (by simp)
  apply h.mono' hm
  filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
    with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact path_kinetic p hν (sub ht)

def kineticDefect {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (q : ℕ) (S : ℝ) (p : LHPath (periodic d) ν a) : ℝ :=
  (∫ t in window S,rate q S t*‖p.1 t‖^2)-
    ‖p.1 (S+1)‖^2-2*ν*(∫ t in window S,weight q S t*dissip (periodic d) p.2.grad t)

/-- The weighted physical kinetic defect has the favorable sign for
every nonnegative start of a unit window. No good-time selection at S
or smoothness on that window is required. -/
theorem kineticDefect_nonneg {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν) (q : ℕ)
    {S : ℝ} (hS : 0 ≤ S) :
    0 ≤ kineticDefect q S p := by
  have sub : window S ⊆ Icc (0:ℝ) (S+1) := fun _ h => ⟨hS.trans h.1,h.2⟩
  have sub0 : window S ⊆ Ici (0:ℝ) := fun t h => (sub h).1
  have hT : 0 ≤ S+1 := by linarith
  have hg := (p.2.finiteDissipation (S+1) hT).mono_set sub
  have later : ∀ᵐ t ∂volume.restrict (window S),
      ‖p.1 (S+1)‖^2+2*ν*(∫ r in Icc t (S+1),dissip (periodic d) p.2.grad r) ≤
        ‖p.1 t‖^2 := by
    filter_upwards [p.2.laterEnergy.filter_mono
      (ae_mono (Measure.restrict_mono sub0 le_rfl)),
      ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht htI
    exact ht (S+1) htI.2
  have H := weighted_later_energy q S ν (fun t => ‖p.1 t‖^2)
    (dissip (periodic d) p.2.grad) (kinetic_integrable p hν hS) hg later
  unfold kineticDefect
  linarith only [H]

#check @weighted_later_energy
#check @kineticDefect_nonneg

end
end AttackOnStokes.Bridges.O2PeriodicKineticDefect
