import Spine.Bridges.O2PeriodicKineticDefect
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# O2: exponential kinetic decay at every physical trace

Use the backward absolutely continuous envelope of a fixed terminal
kinetic energy. The native later-energy inequality and Poincare bound
imply that its exponential integrating factor is nonincreasing.
The physical kinetic energy itself is never differentiated.

No strong energy equality, good-time restart, or regularity assumption
is used. Source candidate only; native compilation remains outstanding.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicExponentialDecay

open MeasureTheory Set Filter
open scoped ENNReal Interval ContDiff Topology
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicKineticDecay O2PeriodicKineticDefect

noncomputable section

/-- Scalar backward-envelope Gronwall lemma, retaining the actual
terminal value even if the energy function is not continuous. -/
theorem backward_exponential (e : ℝ → ℝ) (c A T : ℝ)
    (hc : 0 ≤ c) (hT : 0 ≤ T)
    (he : IntervalIntegrable e volume 0 T)
    (initial : e T+c*(∫ r in 0..T,e r) ≤ A)
    (later : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      e T+c*(∫ r in s..T,e r) ≤ e s) :
    e T ≤ A*Real.exp (-(c*T)) := by
  let J (s : ℝ) := ∫ r in 0..s,e r
  let C := e T+c*J T
  let L (s : ℝ) := C-c*J s
  let Y (s : ℝ) := Real.exp (c*s)*L s
  have hJ : AbsolutelyContinuousOnInterval J 0 T := StokesBand.ac_integral he
  have hC : AbsolutelyContinuousOnInterval (fun _ : ℝ => C) 0 T :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval
  have hcc : AbsolutelyContinuousOnInterval (fun _ : ℝ => c) 0 T :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval
  have hL : AbsolutelyContinuousOnInterval L 0 T :=
    hC.sub (StokesBand.ac_bilinear (ContinuousLinearMap.mul ℝ ℝ) hcc hJ)
  have hExp : ContDiff ℝ 1 (fun s : ℝ => Real.exp (c*s)) := by fun_prop
  have hY : AbsolutelyContinuousOnInterval Y 0 T :=
    StokesBand.ac_bilinear (ContinuousLinearMap.mul ℝ ℝ)
      hExp.contDiffOn.absolutelyContinuousOnInterval hL
  have hLe : ∀ᵐ s ∂volume.restrict (Icc 0 T), L s ≤ e s := by
    filter_upwards [later,ae_restrict_mem (show MeasurableSet (Icc (0:ℝ) T) from measurableSet_Icc)]
      with s hs hmem
    have hEi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 he
    have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hmem.1).2
      (hEi.mono_set (Icc_subset_Icc_right hmem.2))
    have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hmem.2).2
      (hEi.mono_set (Icc_subset_Icc_left hmem.1))
    have H := intervalIntegral.integral_add_adjacent_intervals h1 h2
    change J s+(∫ r in s..T,e r)=J T at H
    have eq : L s=e T+c*(∫ r in s..T,e r) := by
      dsimp only [L,C]
      linear_combination -c*H
    rw [eq]
    exact hs
  have hder : ∀ᵐ s ∂volume.restrict (Icc 0 T), deriv Y s ≤ 0 := by
    have hd := he.ae_hasDerivAt_integral.filter_mono
      (ae_mono (Measure.restrict_le_self (s:=Icc (0:ℝ) T)))
    filter_upwards [hd,hLe,ae_restrict_mem (show MeasurableSet (Icc (0:ℝ) T) from measurableSet_Icc)]
      with s hs hls hmem
    have hu : s ∈ uIcc 0 T := (uIcc_of_le hT).symm ▸ hmem
    have hJs : HasDerivAt J (e s) s := hs hu 0 left_mem_uIcc
    have hLs : HasDerivAt L (-(c*e s)) s :=
      ((hasDerivAt_const s C).sub (hJs.const_mul c)).congr_deriv (by ring)
    have hxs := ((hasDerivAt_id s).const_mul c).exp
    have hYs := hxs.mul hLs
    change HasDerivAt Y _ s at hYs
    rw [hYs.deriv]
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (Real.exp_pos (c*s)).le hc) (sub_nonpos.mpr hls)
    calc
      _ = Real.exp (c*s)*c*(L s-e s) := by ring
      _ ≤ 0 := hn
  have hder' := hder.filter_mono
    (ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self (a:=(0:ℝ)) (b:=T)) le_rfl))
  have hi : (∫ s in 0..T,deriv Y s) ≤ 0 := by
    rw [intervalIntegral.integral_of_le hT]
    exact integral_nonpos_of_ae hder'
  rw [hY.integral_deriv_eq_sub] at hi
  have hY0 : Y 0=C := by simp [Y,L,J]
  have hYT : Y T=Real.exp (c*T)*e T := by dsimp [Y,L,C]; ring
  rw [hY0,hYT] at hi
  have hinit : C ≤ A := initial
  have H : Real.exp (c*T)*e T ≤ A := (sub_nonpos.mp hi).trans hinit
  have B := mul_le_mul_of_nonneg_right H (Real.exp_pos (-(c*T))).le
  calc
    e T = (Real.exp (c*T)*e T)*Real.exp (-(c*T)) := by
      rw [mul_comm (Real.exp (c*T)) (e T),mul_assoc,← Real.exp_add]
      simp
    _ ≤ _ := B

variable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}

/-- Measurable kinetic energy is integrable on every finite slab. -/
theorem kinetic_slab_integrable (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun s => ‖p.1 s‖^2) (Icc 0 T) := by
  have sub : Icc (0:ℝ) T ⊆ Ici 0 := Icc_subset_Ici_self
  have hm := (kinetic_time_measurable p).mono_measure
    (Measure.restrict_mono sub le_rfl)
  have H : IntegrableOn (fun _ : ℝ => ‖a‖^2) (Icc 0 T) :=
    integrableOn_const (by simp)
  apply H.mono' hm
  filter_upwards [ae_restrict_mem (show MeasurableSet (Icc (0:ℝ) T) from measurableSet_Icc)]
    with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact path_kinetic p hν hs.1

/-- All-trace exponential kinetic depletion, uniform over the native
path family. The nonsharp lattice gap one is sufficient. -/
theorem path_kinetic_exponential (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) :
    ‖p.1 T‖^2 ≤ ‖a‖^2*Real.exp (-(2*ν*T)) := by
  let e (s : ℝ) := ‖p.1 s‖^2
  let g := dissip (periodic d) p.2.grad
  have he : IntegrableOn e (Icc 0 T) := kinetic_slab_integrable p hν hT
  have hg : IntegrableOn g (Icc 0 T) := p.2.finiteDissipation T hT
  have hP (s : ℝ) (hs : 0 ≤ s) (hsT : s ≤ T) :
      (∫ r in Icc s T,e r) ≤ ∫ r in Icc s T,g r := by
    have sub : Icc s T ⊆ Icc (0:ℝ) T := Icc_subset_Icc_left hs
    have sub0 : Icc s T ⊆ Ici (0:ℝ) := sub.trans Icc_subset_Ici_self
    exact integral_mono_ae (he.mono_set sub) (hg.mono_set sub)
      ((path_poincare p).filter_mono (ae_mono (Measure.restrict_mono sub0 le_rfl)))
  have h0 : e T+2*ν*(∫ r in 0..T,e r) ≤ ‖a‖^2 := by
    rw [intervalIntegral.integral_of_le hT,← integral_Icc_eq_integral_Ioc]
    have H := mul_le_mul_of_nonneg_left (hP 0 le_rfl hT) (show 0 ≤ 2*ν by positivity)
    exact (add_le_add_left H (e T)).trans (p.2.energy T hT)
  have later : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      e T+2*ν*(∫ r in s..T,e r) ≤ e s := by
    filter_upwards [p.2.laterEnergy.filter_mono
      (ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl)),
      ae_restrict_mem (show MeasurableSet (Icc (0:ℝ) T) from measurableSet_Icc)]
      with s hs hmem
    rw [intervalIntegral.integral_of_le hmem.2,← integral_Icc_eq_integral_Ioc]
    have H := mul_le_mul_of_nonneg_left (hP s hmem.1 hmem.2)
      (show 0 ≤ 2*ν by positivity)
    exact (add_le_add_left H (e T)).trans (hs T hmem.2)
  exact backward_exponential e (2*ν) ‖a‖^2 T (by positivity) hT
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).2 he) h0 later

#check @backward_exponential
#check @path_kinetic_exponential

end
end AttackOnStokes.Bridges.O2PeriodicExponentialDecay
