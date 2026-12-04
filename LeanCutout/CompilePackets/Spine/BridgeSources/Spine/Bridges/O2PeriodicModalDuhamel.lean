import Spine.Bridges.O2PeriodicVectorMomentum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# O2: physical modal Duhamel on the original weak trajectory

Use the absolutely continuous modal primitive from the native weak
momentum equation. A scalar exponential integrating factor yields
the exact formula between arbitrary nonnegative trace times.

The dyadic forcing estimates and parabolic shell-supply criterion
in endpoints/O2_PARABOLIC_SHELL_SUPPLY.md are not asserted as
theorems of this module. This is uncompiled source preparation.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace AttackOnStokes.Bridges.O2PeriodicModalDuhamel

open MeasureTheory Set Filter Function
open scoped ENNReal Interval ContDiff Topology
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicModalTests O2PeriodicModalIntegrability O2PeriodicVectorMomentum

noncomputable section

/-- Integrating factor for an absolutely continuous Bochner path.
No differentiability at the two endpoint traces is needed. -/
theorem damped_factor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (y F : ℝ → E) (c T : ℝ) (hT : 0 ≤ T)
    (hy : AbsolutelyContinuousOnInterval y 0 T)
    (hF : IntervalIntegrable F volume 0 T)
    (hd : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt y (F r-c • y r) r) :
    (∫ r in 0..T,Real.exp (c*r) • F r) =
      Real.exp (c*T) • y T-y 0 := by
  let e (r : ℝ) := Real.exp (c*r)
  let Y (r : ℝ) := e r • y r
  let G (r : ℝ) := e r • F r
  have he : ContDiff ℝ 1 e := by unfold e; fun_prop
  have hY : AbsolutelyContinuousOnInterval Y 0 T :=
    StokesBand.ac_bilinear (ContinuousLinearMap.lsmul ℝ ℝ)
      he.contDiffOn.absolutelyContinuousOnInterval hy
  have hG : IntervalIntegrable G volume 0 T :=
    hF.continuousOn_smul he.continuous.continuousOn
  have hdY : ∀ᵐ r, r ∈ Icc 0 T → HasDerivAt Y (G r) r := by
    filter_upwards [hd] with r hdr hr
    have hexp : HasDerivAt e (e r*c) r := by
      simpa only [e,mul_one] using ((hasDerivAt_id r).const_mul c).exp
    have H := hexp.smul (hdr hr)
    change HasDerivAt Y (e r • (F r-c • y r)+(e r*c) • y r) r at H
    exact H.congr_deriv (by rw [smul_sub,smul_smul,sub_add_cancel]; rfl)
  have H := WeakTime.integral_of_ac hT hY hG hdY
  simpa only [G,Y,e,mul_zero,Real.exp_zero,one_smul] using H

variable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}

def decayRate (d : ℕ) (ν : ℝ) (k : Lattice d) : ℝ :=
  ν*waveRadius d k^2

def projectedForce (p : LHPath (periodic d) ν a)
    (k : Lattice d) (t : ℝ) : CVec d :=
  modeProject d k (convForce d (p.1 t) k)

theorem projectedForce_integrable (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (k : Lattice d) {S T : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) :
    IntervalIntegrable (projectedForce p k) volume S T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hST).2
  exact ((modeProject d k).restrictScalars ℝ).integrable_comp
    (convForce_time_integrable p hν k (S:=S) (T:=T) hS)

theorem weighted_projectedForce_integrable
    (p : LHPath (periodic d) ν a) (hν : 0 < ν) (k : Lattice d)
    (c : ℝ) {S T : ℝ} (hS : 0 ≤ S) (hST : S ≤ T) :
    IntervalIntegrable (fun r => Real.exp (c*r) • projectedForce p k r)
      volume S T := by
  have hc : Continuous (fun r : ℝ => Real.exp (c*r)) := by fun_prop
  exact (projectedForce_integrable p hν k hS hST).continuousOn_smul hc.continuousOn

/-- Exponentially weighted physical trace formula from time zero.
The a.e. derivative is of the genuine absolutely continuous primitive,
which agrees with the actual Fourier trace on the closed slab. -/
theorem native_modal_factor (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (k : Lattice d) {T : ℝ} (hT : 0 ≤ T) :
    (∫ r in 0..T,Real.exp (decayRate d ν k*r) • projectedForce p k r) =
      Real.exp (decayRate d ν k*T) • torusFourier d (p.1 T) k-
        torusFourier d (p.1 0) k := by
  rcases eq_or_lt_of_le hT with hz | hp
  · subst T
    simp
  · let y (r : ℝ) := torusFourier d a k + ∫ s in 0..r,modalRHS d ν p.1 k s
    obtain ⟨hac,hy,hd⟩ := native_modal_primitive p hν k hp
    change AbsolutelyContinuousOnInterval y 0 T at hac
    change EqOn (fun r => torusFourier d (p.1 r) k) y (Icc 0 T) at hy
    have hd' : ∀ᵐ r, r ∈ Icc 0 T →
        HasDerivAt y (projectedForce p k r-decayRate d ν k • y r) r := by
      filter_upwards [hd] with r hdr hr
      have H := hdr hr
      change HasDerivAt y (modalRHS d ν p.1 k r) r at H
      simpa only [modalRHS,projectedForce,decayRate,hy hr] using H
    have H := damped_factor y (projectedForce p k) (decayRate d ν k) T hT
      hac (projectedForce_integrable p hν k le_rfl hT) hd'
    rw [← hy (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩),
      ← hy (show (0:ℝ) ∈ Icc 0 T from ⟨le_rfl,hT⟩)] at H
    exact H

/-- Exact Duhamel formula for the original periodic modal coefficient
between arbitrary nonnegative times, with the physical forcing and
the original Leray projection. No good-time energy restart is needed. -/
theorem native_modal_duhamel (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (k : Lattice d) {S T : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) :
    torusFourier d (p.1 T) k =
      Real.exp (-(decayRate d ν k*(T-S))) • torusFourier d (p.1 S) k+
      ∫ r in S..T,Real.exp (-(decayRate d ν k*(T-r))) • projectedForce p k r := by
  let c := decayRate d ν k
  let z (r : ℝ) := torusFourier d (p.1 r) k
  let G (r : ℝ) := Real.exp (c*r) • projectedForce p k r
  have hT := hS.trans hST
  have Hs := native_modal_factor p hν k hS
  have Ht := native_modal_factor p hν k hT
  change (∫ r in 0..S,G r)=Real.exp (c*S) • z S-z 0 at Hs
  change (∫ r in 0..T,G r)=Real.exp (c*T) • z T-z 0 at Ht
  have Hcat := intervalIntegral.integral_add_adjacent_intervals
    (weighted_projectedForce_integrable p hν k c le_rfl hS)
    (weighted_projectedForce_integrable p hν k c hS hST)
  change (∫ r in 0..S,G r)+(∫ r in S..T,G r)=(∫ r in 0..T,G r) at Hcat
  rw [Hs,Ht] at Hcat
  have H : Real.exp (c*T) • z T=Real.exp (c*S) • z S+∫ r in S..T,G r := by
    have H' := congrArg (fun v : CVec d => v+z 0) Hcat
    calc
      _ = (Real.exp (c*T) • z T-z 0)+z 0 := by abel
      _ = (Real.exp (c*S) • z S-z 0+(∫ r in S..T,G r))+z 0 := H'.symm
      _ = _ := by abel
  have hsc : Real.exp (-(c*T))*Real.exp (c*S)=Real.exp (-(c*(T-S))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  change z T=Real.exp (-(c*(T-S))) • z S+
    ∫ r in S..T,Real.exp (-(c*(T-r))) • projectedForce p k r
  calc
    z T=Real.exp (-(c*T)) • (Real.exp (c*T) • z T) := by
      rw [smul_smul,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_smul]
    _ =Real.exp (-(c*T)) • (Real.exp (c*S) • z S+∫ r in S..T,G r) :=
      congrArg (fun v : CVec d => Real.exp (-(c*T)) • v) H
    _ = _ := by
      rw [smul_add,smul_smul,hsc,← intervalIntegral.integral_smul]
      congr 1
      apply intervalIntegral.integral_congr
      intro r _
      unfold G
      rw [smul_smul,← Real.exp_add]
      exact congrArg (fun x : ℝ => Real.exp x • projectedForce p k r) (by ring)

#check @damped_factor
#check @native_modal_factor
#check @native_modal_duhamel

end
end AttackOnStokes.Bridges.O2PeriodicModalDuhamel
