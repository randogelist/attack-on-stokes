import Spine.Bridges.O2PeriodicTriadEvolution
import Spine.Bridges.O2PeriodicCappedAdmission

/-!
# O2: recent signed memory and remote inner forcing

The exact fixed-triad evolution may be restarted at any physical
nonnegative time. A remote inner convolution, whose output is below
half its cutoff, is paid by the native gradient energy with an
inverse square of the remote cutoff.

These are the fixed-triad and fixed-row ingredients of
endpoints/O2_RECENT_LOCAL_QUARTIC_MEMORY.md.
The uniform block/time summation theorem is presently on paper.
Uncompiled source preparation; no nonlinear depletion premise is
proved by this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.O2PeriodicRecentMemoryCore

open MeasureTheory Set Filter Function
open scoped ENNReal Interval BigOperators InnerProductSpace
open D3_QFB.EnergyPath WeakQFDimensional O2PeriodicSignedWork
open O2PeriodicModalTests O2PeriodicModalIntegrability
open O2PeriodicConvectionReadout O2PeriodicTriadSwap
open O2PeriodicMixedShift O2PeriodicKineticCalibration
open O2PeriodicGradientReadout O2PeriodicCapCalibration
open O2PeriodicTriadEvolution O2PeriodicCappedAdmission

noncomputable section

variable {d : ℕ} {ν : ℝ} {a : Field (periodic d)}

theorem supply_interval (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (x : Pair d) {S T : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) :
    IntervalIntegrable (quarticSupply p x) volume S T := by
  rcases eq_or_lt_of_le (hS.trans hST) with h | h
  · have hT : T=0 := h.symm
    subst T
    have H : S=0 := le_antisymm hST hS
    subst S
    simp
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hST).2
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le h.le).1
      (quartic_integrable p hν x h)).mono_set (Icc_subset_Icc_left hS)

theorem weighted_supply_interval (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (x : Pair d) (c : ℝ) {S T : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) :
    IntervalIntegrable (fun r => Real.exp (c*r)*quarticSupply p x r)
      volume S T :=
  (supply_interval p hν x hS hST).continuousOn_mul
    (show Continuous (fun r : ℝ => Real.exp (c*r)) by fun_prop).continuousOn

theorem triad_factor_nonneg (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (x : Pair d) {T : ℝ} (hT : 0 ≤ T) :
    (∫ r in 0..T,Real.exp (triadRate d ν x*r)*quarticSupply p x r) =
      Real.exp (triadRate d ν x*T)*transfer d (p.1 T) x-
        transfer d (p.1 0) x := by
  rcases eq_or_lt_of_le hT with h | h
  · subst T
    simp
  · exact native_triad_factor p hν x h

/-- Arbitrary-start variation of constants, with both endpoints
the original physical signed Fourier transfer. -/
theorem native_triad_duhamel (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (x : Pair d) {S T : ℝ}
    (hS : 0 ≤ S) (hST : S ≤ T) :
    transfer d (p.1 T) x =
      Real.exp (-(triadRate d ν x*(T-S)))*transfer d (p.1 S) x+
      ∫ r in S..T,Real.exp (-(triadRate d ν x*(T-r)))*quarticSupply p x r := by
  let c := triadRate d ν x
  let z (r : ℝ) := transfer d (p.1 r) x
  let G (r : ℝ) := Real.exp (c*r)*quarticSupply p x r
  have Hs := triad_factor_nonneg p hν x hS
  have Ht := triad_factor_nonneg p hν x (hS.trans hST)
  change (∫ r in 0..S,G r)=Real.exp (c*S)*z S-z 0 at Hs
  change (∫ r in 0..T,G r)=Real.exp (c*T)*z T-z 0 at Ht
  have Hcat := intervalIntegral.integral_add_adjacent_intervals
    (weighted_supply_interval p hν x c le_rfl hS)
    (weighted_supply_interval p hν x c hS hST)
  change (∫ r in 0..S,G r)+(∫ r in S..T,G r)=(∫ r in 0..T,G r) at Hcat
  rw [Hs,Ht] at Hcat
  have H : Real.exp (c*T)*z T=Real.exp (c*S)*z S+∫ r in S..T,G r := by
    linarith only [Hcat]
  have hsc : Real.exp (-(c*T))*Real.exp (c*S)=Real.exp (-(c*(T-S))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hmem : Real.exp (-(c*T))*(∫ r in S..T,G r)=
      ∫ r in S..T,Real.exp (-(c*(T-r)))*quarticSupply p x r := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    unfold G
    rw [← mul_assoc,← Real.exp_add]
    exact congrArg (fun v : ℝ => Real.exp v*quarticSupply p x r) (by ring)
  change z T=Real.exp (-(c*(T-S)))*z S+
    ∫ r in S..T,Real.exp (-(c*(T-r)))*quarticSupply p x r
  calc
    z T=Real.exp (-(c*T))*(Real.exp (c*T)*z T) := by
      rw [← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
    _ =Real.exp (-(c*T))*(Real.exp (c*S)*z S+∫ r in S..T,G r) :=
      congrArg (fun v : ℝ => Real.exp (-(c*T))*v) H
    _ = _ := by rw [mul_add,hmem,← mul_assoc,hsc]

theorem native_triad_recent (p : LHPath (periodic d) ν a)
    (hν : 0 < ν) (x : Pair d) {t τ : ℝ}
    (hτ : 0 ≤ τ) (ht : τ ≤ t) :
    transfer d (p.1 t) x =
      Real.exp (-(triadRate d ν x*τ))*transfer d (p.1 (t-τ)) x+
      ∫ r in (t-τ)..t,Real.exp (-(triadRate d ν x*(t-r)))*quarticSupply p x r := by
  have H := native_triad_duhamel p hν x
    (S:=t-τ) (T:=t) (sub_nonneg.mpr ht) (sub_le_self t hτ)
  rw [show t-(t-τ)=τ by ring] at H
  exact H

/-- A remote pair has at least one input above the prescribed
inner cutoff. For a small output, both inputs are then large. -/
def remoteRegion (d : ℕ) (M : ℝ) (h j : Lattice d) : Prop :=
  M ≤ max (waveRadius d j) (waveRadius d (h-j))

theorem remote_pair_radii (d : ℕ) {M : ℝ} (h j : Lattice d)
    (hout : waveRadius d h ≤ M/2) (far : remoteRegion d M h j) :
    M/2 ≤ waveRadius d j ∧ M/2 ≤ waveRadius d (h-j) := by
  have hj : waveRadius d j ≤ waveRadius d h+waveRadius d (h-j) := by
    have H : h+(-(h-j))=j := by abel
    simpa only [H,radius_neg] using waveRadius_add_le d h (-(h-j))
  have hl : waveRadius d (h-j) ≤ waveRadius d h+waveRadius d j := by
    simpa only [sub_eq_add_neg,radius_neg] using waveRadius_add_le d h (-j)
  unfold remoteRegion at far
  rcases le_max_iff.mp far with H | H
  · constructor <;> linarith only [H,hout,hj]
  · constructor <;> linarith only [H,hout,hl]

def remoteTerm (d : ℕ) (M : ℝ) (u : Field (periodic d)) (h j : Lattice d) :
    CVec d :=
  if remoteRegion d M h j then forceTerm d u h j else 0

def nearTerm (d : ℕ) (M : ℝ) (u : Field (periodic d)) (h j : Lattice d) :
    CVec d :=
  if remoteRegion d M h j then 0 else forceTerm d u h j

def remoteForce (d : ℕ) (M : ℝ) (u : Field (periodic d)) (h : Lattice d) :
    CVec d :=
  modeProject d h (∑' j,remoteTerm d M u h j)

def nearForce (d : ℕ) (M : ℝ) (u : Field (periodic d)) (h : Lattice d) :
    CVec d :=
  modeProject d h (∑ j ∈ capCover d M,nearTerm d M u h j)

theorem masked_force_abs (d : ℕ) (u : Field (periodic d))
    (h : Lattice d) (P : Lattice d → Prop) [DecidablePred P] :
    Summable (fun j => ‖if P j then forceTerm d u h j else (0:CVec d)‖) := by
  have H := forceTerm_abs_summable d u h
  apply summable_of_sum_le (c:=∑' j,‖forceTerm d u h j‖) (fun _ => norm_nonneg _)
  intro F
  exact (Finset.sum_le_sum (s:=F) (fun j _ => by
    by_cases hj : P j <;> simp [hj,norm_nonneg])).trans
    (sum_le_hasSum F (fun _ _ => norm_nonneg _) H.hasSum)

/-- Exact split of the original projected forcing, with a finite
near part and the actual absolutely summable remote part. -/
theorem native_force_split (d : ℕ) (M : ℝ) (u : Field (periodic d))
    (h : Lattice d) :
    modeProject d h (convForce d u h)=remoteForce d M u h+nearForce d M u h := by
  classical
  have hr : Summable (remoteTerm d M u h) :=
    Summable.of_norm (masked_force_abs d u h (remoteRegion d M h))
  have hn : Summable (nearTerm d M u h) := by
    apply Summable.of_norm
    apply (masked_force_abs d u h (fun j => ¬remoteRegion d M h j)).congr
    intro j
    by_cases hj : remoteRegion d M h j <;> simp [nearTerm,hj]
  have off (j : Lattice d) (hj : j ∉ capCover d M) : nearTerm d M u h j=0 := by
    have H : remoteRegion d M h j :=
      (capCover_spec d M j hj).trans (le_max_left _ _)
    simp [nearTerm,H]
  have H : HasSum (forceTerm d u h)
      ((∑' j,remoteTerm d M u h j)+(∑' j,nearTerm d M u h j)) := by
    apply (hr.hasSum.add hn.hasSum).congr_fun
    intro j
    by_cases hj : remoteRegion d M h j <;> simp [remoteTerm,nearTerm,hj]
  have eq := (force_hasSum d u h).unique H
  rw [eq,map_add,tsum_eq_sum off]
  rfl

theorem tail_mode_paid (d : ℕ) (u : Field (periodic d))
    {M : ℝ} (hM : 0 < M) (j : Lattice d)
    (hj : M/2 ≤ waveRadius d j) :
    ‖torusFourier d u j‖^2 ≤ (4/M^2)*modeSq d 2 u j := by
  have hz : j ≠ 0 := by
    intro H
    subst j
    have H : waveRadius d (0 : Lattice d)=0 := by simp [waveRadius,latticeVector]
    rw [H] at hj
    linarith
  have H := pow_le_pow_left₀ (show 0 ≤ M/2 by positivity) hj 2
  have K : M^2 ≤ 4*waveRadius d j^2 := by nlinarith only [H]
  have B := mul_le_mul_of_nonneg_right K (sq_nonneg ‖torusFourier d u j‖)
  simp only [modeSq,hz,if_false]
  calc
    _ = (M^2*‖torusFourier d u j‖^2)/M^2 := by
      field_simp [hM.ne']
    _ ≤ (4*waveRadius d j^2*‖torusFourier d u j‖^2)/M^2 :=
      div_le_div_of_nonneg_right B (sq_nonneg M)
    _ = _ := by ring

/-- Fixed-row quantitative ultraviolet estimate. The full actual
gradient sum pays the two remote input slots by injective shifts. -/
theorem remoteForce_bound_of_gradient_sum (d : ℕ) (u : Field (periodic d))
    {M D : ℝ} (hM : 0 < M) (h : Lattice d)
    (hout : waveRadius d h ≤ M/2)
    (G : HasSum (fun j => modeSq d 2 u j) D) :
    ‖remoteForce d M u h‖ ≤ (4*waveRadius d h/M^2)*D := by
  have dom (j : Lattice d) :
      ‖remoteTerm d M u h j‖ ≤ (2*waveRadius d h/M^2)*
        (modeSq d 2 u j+modeSq d 2 u (h-j)) := by
    by_cases far : remoteRegion d M h j
    · obtain ⟨hj,hl⟩ := remote_pair_radii d h j hout far
      have Hj := tail_mode_paid d u hM j hj
      have Hl := tail_mode_paid d u hM (h-j) hl
      have amgm : ‖torusFourier d u j‖*‖torusFourier d u (h-j)‖ ≤
          (‖torusFourier d u j‖^2+‖torusFourier d u (h-j)‖^2)/2 := by
        nlinarith only [sq_nonneg (‖torusFourier d u j‖-‖torusFourier d u (h-j)‖)]
      rw [remoteTerm,if_pos far]
      calc
        _ ≤ waveRadius d h*(‖torusFourier d u j‖*‖torusFourier d u (h-j)‖) :=
          forceTerm_bound d u h j
        _ ≤ waveRadius d h*((‖torusFourier d u j‖^2+‖torusFourier d u (h-j)‖^2)/2) :=
          mul_le_mul_of_nonneg_left amgm (waveRadius_nonneg d h)
        _ ≤ waveRadius d h*(((4/M^2)*modeSq d 2 u j+(4/M^2)*modeSq d 2 u (h-j))/2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (add_le_add Hj Hl) (by norm_num))
            (waveRadius_nonneg d h)
        _ = _ := by ring
    · rw [remoteTerm,if_neg far,norm_zero]
      exact mul_nonneg (by positivity)
        (add_nonneg (modeSq_nonneg d 2 u j) (modeSq_nonneg d 2 u (h-j)))
  have cap (P : Finset (Lattice d)) :
      (∑ j ∈ P,‖remoteTerm d M u h j‖) ≤ (4*waveRadius d h/M^2)*D := by
    have H := finite_two_slots P (fun j => modeSq d 2 u j) G
      (modeSq_nonneg d 2 u) (show 0 ≤ 2*waveRadius d h/M^2 by positivity)
      (Function.Embedding.refl _) (shiftReverse d h)
      (fun j => ‖remoteTerm d M u h j‖) (fun j _ => dom j)
    exact H.trans_eq (by ring)
  have hs : Summable (fun j => ‖remoteTerm d M u h j‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) cap
  unfold remoteForce modeProject
  exact (Submodule.norm_starProjection_apply_le ((ℂ ∙ modeWave d h)ᗮ) _).trans
    ((norm_tsum_le_tsum_norm hs).trans (hasSum_le_of_sum_le hs.hasSum cap))

/-- The remote forcing estimate on the ORIGINAL physical gradient
readout, with no critical Sobolev premise. -/
theorem native_remote_force_ae (p : LHPath (periodic d) ν a)
    {M : ℝ} (hM : 0 < M) (h : Lattice d) (hout : waveRadius d h ≤ M/2) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      ‖remoteForce d M (p.1 t) h‖ ≤
        (4*waveRadius d h/M^2)*dissip (periodic d) p.2.grad t := by
  filter_upwards [native_gradient_readout d ν a p] with t ht
  obtain ⟨g,same,G⟩ := ht
  have H := gradient_modes_hasSum d (p.1 t) g G
  rw [gradient_norm_readout g (p.2.grad t) same] at H
  exact remoteForce_bound_of_gradient_sum d (p.1 t) hM h hout H

#check @native_triad_recent
#check @native_force_split
#check @remoteForce_bound_of_gradient_sum
#check @native_remote_force_ae

end
end AttackOnStokes.Bridges.O2PeriodicRecentMemoryCore
