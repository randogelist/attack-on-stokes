import Spine.Bridges.O2PeriodicVectorMomentum
import Spine.Bridges.O2PeriodicLateWindow

/-!
# O2: finite-window energy identity from the native modal primitives

Every calculation is on an individual physical Fourier mode or a finite
set of modes. Use the actual absolutely continuous modal primitive
with its exact trace endpoints, remove the Leray projection in its
energy pairing, and apply the absolutely continuous product rule with
the translated polynomial weight. No full kinetic energy equality,
critical Sobolev regularity, or infinite nonlinear sum is assumed.

The final receiver has only the separate LateRelativeDepletion premise
in d >= 4; the low-dimensional receiver is independent of it.
This is source preparation, not a native compiler or certification pass.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.O2PeriodicWindowBalance

open MeasureTheory Set Filter
open scoped ENNReal Interval BigOperators InnerProductSpace ContDiff Topology
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork O2PeriodicKineticCalibration O2PeriodicGradientReadout
open O2PeriodicModalTests O2PeriodicModalIntegrability O2PeriodicVectorMomentum
open O2PeriodicLateWindow

noncomputable section

def modeWork (d q : ℕ) (u : Field (periodic d)) (k : Lattice d) : ℝ :=
  if k = 0 then 0 else
    2 * waveRadius d k ^ q * ⟪convForce d u k,torusFourier d u k⟫_ℝ

theorem signedWork_modes (d q : ℕ) (F : Finset (Lattice d))
    (u : Field (periodic d)) :
    signedWork d q F u = ∑ k ∈ F, modeWork d q u k := rfl

theorem modeSq_continuous {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (m : ℕ) (k : Lattice d) :
    ContinuousOn (fun t => modeSq d m (p.1 t) k) (Ici 0) := by
  classical
  by_cases hk : k=0
  · simpa [modeSq,hk] using (continuousOn_const (c:=(0:ℝ)) :
      ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ici 0))
  · simpa only [modeSq,hk,if_false] using
      (continuousOn_const (c:=waveRadius d k^m)).mul ((modal_continuous p k).norm.pow 2)

theorem finiteSq_continuous {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (m : ℕ) (F : Finset (Lattice d)) :
    ContinuousOn (fun t => finiteSq d m F (p.1 t)) (Ici 0) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [finiteSq]
  | insert k F hk ih =>
      simpa only [finiteSq,Finset.sum_insert hk] using (modeSq_continuous p m k).add ih

private theorem window_nonnegative {S : ℝ} (hS : 0 ≤ S) :
    window S ⊆ Ici (0:ℝ) := fun _ h => hS.trans h.1

theorem weight_continuous (q : ℕ) (S : ℝ) :
    Continuous (fun t => momentWeight q 1 (t-S)) := by
  unfold momentWeight
  fun_prop

theorem rate_continuous (q : ℕ) (S : ℝ) :
    Continuous (fun t => momentRate q 1 (t-S)) := by
  unfold momentRate
  fun_prop

theorem weight_derivative (q : ℕ) (S t : ℝ) :
    HasDerivAt (fun r => momentWeight q 1 (r-S)) (momentRate q 1 (t-S)) t := by
  have H := ((hasDerivAt_id t).sub_const S).pow (q+1)
  simpa [momentWeight,momentRate,Nat.cast_succ] using H

theorem modeWork_integrable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν)
    (q : ℕ) (k : Lattice d) {S T : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun t => modeWork d q (p.1 t) k) (Icc S T) := by
  classical
  by_cases hk : k=0
  · simp [modeWork,hk]
  · have hF := convForce_time_integrable p hν k (S:=S) (T:=T) hS
    have hZc : ContinuousOn (fun t => torusFourier d (p.1 t) k) (Icc S T) :=
      (modal_continuous p k).mono (fun _ h => hS.trans h.1)
    have hZi := hZc.integrableOn_Icc
    have hi : IntegrableOn
        (fun t => ⟪convForce d (p.1 t) k,torusFourier d (p.1 t) k⟫_ℝ) (Icc S T) := by
      apply (hF.norm.const_mul ‖a‖).mono'
        (hF.aestronglyMeasurable.inner hZi.aestronglyMeasurable)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
      have h := le_of_sq_le_sq (path_kinetic p hν (hS.trans ht.1)) (norm_nonneg a)
      calc
        _ ≤ ‖convForce d (p.1 t) k‖ * ‖torusFourier d (p.1 t) k‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖convForce d (p.1 t) k‖ * ‖a‖ :=
          mul_le_mul_of_nonneg_left ((modal_bound d (p.1 t) k).trans h) (norm_nonneg _)
        _ = _ := mul_comm _ _
    simpa only [modeWork,hk,if_false] using hi.const_mul (2*waveRadius d k^q)

theorem weighted_modeWork_integrable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν) (q : ℕ) (k : Lattice d)
    {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun t => momentWeight q 1 (t-S)*modeWork d q (p.1 t) k)
      (window S) := by
  have hs : S ≤ S+1 := by linarith
  have H := (intervalIntegrable_iff_integrableOn_Icc_of_le hs).2
    (modeWork_integrable p hν q k (S:=S) (T:=S+1) hS)
  have W := H.continuousOn_mul (weight_continuous q S).continuousOn
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs).1 W

private theorem real_inner_complex {d : ℕ} (x y : CVec d) :
    ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  simp [PiLp.inner_apply,Complex.re_sum]

theorem real_projection_pairing {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (k : Lattice d) {t : ℝ} (ht : 0 ≤ t)
    (f : CVec d) :
    ⟪modeProject d k f,torusFourier d (p.1 t) k⟫_ℝ =
      ⟪f,torusFourier d (p.1 t) k⟫_ℝ := by
  simp only [real_inner_complex,projection_pairing p ht k f]

/-- At every time of a physical slab the modal derivative has the
correct real energy pairing; pressure is eliminated by transversality. -/
theorem modal_energy_pair {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) (k : Lattice d) (hk : k ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    waveRadius d k^q*(2*⟪torusFourier d (p.1 t) k,modalRHS d ν p.1 k t⟫_ℝ) =
      modeWork d q (p.1 t) k-2*ν*modeSq d (q+2) (p.1 t) k := by
  rw [real_inner_comm,modalRHS,inner_sub_left,real_inner_smul_left,
    real_projection_pairing p k ht,real_inner_self_eq_norm_sq]
  simp only [modeWork,modeSq,hk,if_false,pow_add]
  ring

/-- Weighted finite-mode identity on the original path, on an arbitrary
translated unit interval. The starting time need not be a good energy
restart. The time-zero primitive is used only one mode at a time. -/
theorem single_window_identity {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (hν : 0 < ν) (q : ℕ) (k : Lattice d)
    {S : ℝ} (hS : 0 ≤ S) :
    modeSq d q (p.1 (S+1)) k+
      2*ν*(∫ t in window S, momentWeight q 1 (t-S)*modeSq d (q+2) (p.1 t) k) =
    (∫ t in window S, momentRate q 1 (t-S)*modeSq d q (p.1 t) k)+
      (∫ t in window S, momentWeight q 1 (t-S)*modeWork d q (p.1 t) k) := by
  classical
  by_cases hk : k=0
  · simp [modeSq,modeWork,hk]
  have hT : 0 < S+1 := by linarith
  have hs : S ≤ S+1 := by linarith
  let y (t : ℝ) := torusFourier d a k + ∫ r in 0..t, modalRHS d ν p.1 k r
  obtain ⟨hac,hy,hd⟩ := native_modal_primitive p hν k hT
  change AbsolutelyContinuousOnInterval y 0 (S+1) at hac
  change EqOn (fun t => torusFourier d (p.1 t) k) y (Icc 0 (S+1)) at hy
  let w (t : ℝ) := momentWeight q 1 (t-S)
  let A (t : ℝ) := w t*(waveRadius d k^q*‖y t‖^2)
  have hsquare : AbsolutelyContinuousOnInterval (fun t => ‖y t‖^2) 0 (S+1) := by
    have H := StokesBand.ac_bilinear (innerSL ℝ) hac hac
    change AbsolutelyContinuousOnInterval (fun t => ⟪y t,y t⟫_ℝ) 0 (S+1) at H
    simpa only [real_inner_self_eq_norm_sq] using H
  have hc : AbsolutelyContinuousOnInterval
      (fun t : ℝ => waveRadius d k^q) 0 (S+1) :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval
  have hw : ContDiff ℝ 1 w := by unfold w momentWeight; fun_prop
  have hAc : AbsolutelyContinuousOnInterval A 0 (S+1) :=
    StokesBand.ac_bilinear (ContinuousLinearMap.mul ℝ ℝ)
      hw.contDiffOn.absolutelyContinuousOnInterval
      (StokesBand.ac_bilinear (ContinuousLinearMap.mul ℝ ℝ) hc hsquare)
  have hAw : AbsolutelyContinuousOnInterval A S (S+1) := by
    apply hAc.mono
    rw [uIcc_of_le hs,uIcc_of_le hT.le]
    exact Icc_subset_Icc hS le_rfl
  have hstart : A S=0 := by simp [A,w,momentWeight]
  have hend : A (S+1)=modeSq d q (p.1 (S+1)) k := by
    have H := hy (show S+1 ∈ Icc 0 (S+1) from ⟨hT.le,le_rfl⟩)
    simp [A,w,momentWeight,modeSq,hk,← H]
  let R (t : ℝ) := momentRate q 1 (t-S)*modeSq d q (p.1 t) k
  let V (t : ℝ) := momentWeight q 1 (t-S)*modeSq d (q+2) (p.1 t) k
  let W (t : ℝ) := momentWeight q 1 (t-S)*modeWork d q (p.1 t) k
  have hR : IntegrableOn R (window S) :=
    (((rate_continuous q S).continuousOn).mul
      ((modeSq_continuous p q k).mono (window_nonnegative hS))).integrableOn_Icc
  have hV : IntegrableOn V (window S) :=
    (((weight_continuous q S).continuousOn).mul
      ((modeSq_continuous p (q+2) k).mono (window_nonnegative hS))).integrableOn_Icc
  have hW : IntegrableOn W (window S) := weighted_modeWork_integrable p hν q k hS
  have hder : (∫ t in S..S+1, deriv A t) =
      ∫ t in S..S+1, R t + W t-2*ν*V t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hd] with t hdt ht
    have htI : t ∈ Icc S (S+1) := (uIcc_of_le hs) ▸ (uIoc_subset_uIcc ht)
    have ht0 : t ∈ Icc 0 (S+1) := ⟨hS.trans htI.1,htI.2⟩
    have H := (hdt ht0).norm_sq
    have H' := H.const_mul (waveRadius d k^q)
    have HA := (weight_derivative q S t).mul H'
    change HasDerivAt A _ t at HA
    rw [HA.deriv,← hy ht0]
    have K := modal_energy_pair p q k hk ht0.1
    have Kw := congrArg (fun x : ℝ => momentWeight q 1 (t-S)*x) K
    dsimp only [R,V,W,w]
    simp only [modeSq,hk,if_false] at Kw ⊢
    nlinarith only [Kw]
  have hFTC := hAw.integral_deriv_eq_sub
  rw [hder,hstart,sub_zero,hend] at hFTC
  rw [intervalIntegral.integral_of_le hs,← integral_Icc_eq_integral_Ioc] at hFTC
  change (∫ t in window S, R t+W t-2*ν*V t) = _ at hFTC
  have hsplit : (∫ t in window S, R t+W t-2*ν*V t) =
      (∫ t in window S,R t)+(∫ t in window S,W t)-
        2*ν*(∫ t in window S,V t) := by
    rw [integral_sub (hR.add hW) (hV.const_mul _),integral_add hR hW,integral_const_mul]
  rw [hsplit] at hFTC
  exact (by dsimp only [R,V,W] at hFTC; linarith only [hFTC])

/-- Sum only finite identities and genuinely integrable finite densities. -/
theorem native_window_balance (d q : ℕ) (ν : ℝ) (hν : 0 < ν) :
    NativeWindowBalance d q ν := by
  intro a p S hS
  have sub := window_nonnegative hS
  have hC (m : ℕ) (F : Finset (Lattice d)) :
      IntegrableOn (fun t => finiteSq d m F (p.1 t)) (window S) :=
    ((finiteSq_continuous p m F).mono sub).integrableOn_Icc
  have hV (F : Finset (Lattice d)) :
      IntegrableOn (fun t => momentWeight q 1 (t-S)*finiteSq d (q+2) F (p.1 t))
        (window S) :=
    ((weight_continuous q S).continuousOn.mul
      ((finiteSq_continuous p (q+2) F).mono sub)).integrableOn_Icc
  have hR (F : Finset (Lattice d)) :
      IntegrableOn (fun t => momentRate q 1 (t-S)*finiteSq d q F (p.1 t))
        (window S) :=
    ((rate_continuous q S).continuousOn.mul
      ((finiteSq_continuous p q F).mono sub)).integrableOn_Icc
  have hW (F : Finset (Lattice d)) :
      IntegrableOn (fun t => momentWeight q 1 (t-S)*signedWork d q F (p.1 t))
        (window S) := by
    simp_rw [signedWork_modes,Finset.mul_sum]
    exact integrable_finsetSum F (fun k _ => weighted_modeWork_integrable p hν q k hS)
  refine ⟨hC (q+2),hV,hR,hW,?_⟩
  intro F
  have rint (k : Lattice d) :
      IntegrableOn (fun t => momentRate q 1 (t-S)*modeSq d q (p.1 t) k)
        (window S) :=
    ((rate_continuous q S).continuousOn.mul
      ((modeSq_continuous p q k).mono sub)).integrableOn_Icc
  have vint (k : Lattice d) :
      IntegrableOn (fun t => momentWeight q 1 (t-S)*modeSq d (q+2) (p.1 t) k)
        (window S) :=
    ((weight_continuous q S).continuousOn.mul
      ((modeSq_continuous p (q+2) k).mono sub)).integrableOn_Icc
  have H := Finset.sum_congr (s:=F) rfl
    (fun k _ => single_window_identity p hν q k hS)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at H
  unfold weightedV weightedW finiteSq
  simp_rw [signedWork_modes,Finset.mul_sum]
  rw [integral_finsetSum F (fun k _ => vint k),
    integral_finsetSum F (fun k _ => rint k),
    integral_finsetSum F (fun k _ => weighted_modeWork_integrable p hν q k hS)]
  exact H

/-- The native calibration premise is removed at source level. For d>=5
the separate nonlinear depletion hypothesis is still the open frontier. -/
theorem O2_PERIODIC_ADMISSION_OF_DEPLETION
    (d : ℕ) (hd : 4 ≤ d) (D ν : ℝ) (hD : 0 < D) (hν : 0 < ν)
    (depletion : LateRelativeDepletion d (d-4) ν) :
    HilbertAdmission (periodic d) (torusSq d (d-2)) D ν :=
  O2_PERIODIC_ADMISSION_OF_LATE_RELATIVE_WORK d hd D ν hD hν
    (native_window_balance d (d-4) ν hν) depletion

/-- Unified dimensional receiver, using the previously constructed
low-dimensional proof below five. -/
theorem O2_PERIODIC_ADMISSION_DIMENSIONAL
    (d : ℕ) (hd : 2 ≤ d) (D ν : ℝ) (hD : 0 < D) (hν : 0 < ν)
    (depletion : 5 ≤ d → LateRelativeDepletion d (d-4) ν) :
    HilbertAdmission (periodic d) (torusSq d (d-2)) D ν := by
  by_cases h : d ≤ 4
  · exact O2_PERIODIC_ADMISSION_LE_FOUR d hd h D ν hD hν
  · exact O2_PERIODIC_ADMISSION_OF_DEPLETION d (by omega) D ν hD hν
      (depletion (by omega))

#check @single_window_identity
#check @native_window_balance
#check @O2_PERIODIC_ADMISSION_OF_DEPLETION
#check @O2_PERIODIC_ADMISSION_DIMENSIONAL

end
end AttackOnStokes.Bridges.O2PeriodicWindowBalance
