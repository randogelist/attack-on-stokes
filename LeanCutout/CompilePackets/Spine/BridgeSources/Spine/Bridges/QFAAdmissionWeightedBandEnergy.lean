import Spine.Bridges.O2PeriodicKineticDefect
import Spine.Bridges.O3MomentumLocalization
import Spine.Bridges.QFAAdmissionMixedCascade

/-!
# O1/M3: physical kinetic defect and Hilbert band-energy receiver

Reuse the O2 weighted_later_energy theorem (which is scalar and
domain-independent). Prove the measurability and integrability of
the original Euclidean kinetic trace directly from its joint raw
representative, as well as the favorable weighted defect sign.
No assumption of full kinetic energy equality is made.

Separately, a dense set of scalar weak-time pairings identifies
an actual Hilbert path with its Bochner primitive. Apply the
absolutely continuous product rule to the weighted squared norm.
The Hilbert space can be a closed transverse Fourier band, including
the real subspace appropriate for the physical readout. Its density
and its vector-valued momentum RHS are separate inputs.

For the intended cap, z(t)=sqrt(A_L) times the Fourier velocity,
where A_L is the nonnegative bounded complement of b_L. Then
||z||^2 is the low-band correction. Once its dense scalar weak
momentum tests have been calibrated and its RHS assembled, the
weighted Hilbert identity yields the exact correction to the
nonnegative kinetic defect. Subtraction keeps the term
(1+L)^m * kineticDefect with its favorable sign.

This file provides the time-calculus and original-trace bridge,
not the missing arbitrary-dimensional band-test PDE identity.
All declarations are uncompiled candidates. No claim of temporal
all-high depletion, native work pass, or final O1 closure is made.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace AttackOnStokes.Bridges.QFAAdmissionWeightedBandEnergy

open MeasureTheory Set Filter
open scoped ENNReal Interval InnerProductSpace ContDiff Topology
open D3_QFB.EnergyPath WeakQFDimensional
open O2PeriodicLateWindow O2PeriodicKineticDefect O2PeriodicWindowBalance

noncomputable section

section Kinetic

variable {d : ℕ} {ν : ℝ} {a : Field (euclidean d)}

/-- This is the norm of the original physical L2 trace, not the norm
of a time-selected Fourier representative. -/
theorem kinetic_readout (v : Field (euclidean d)) :
    (∫ x : Vec d, ‖v x‖^2) = ‖v‖^2 := by
  have h := L2.inner_def (𝕜:=ℝ) v v
  simpa only [real_inner_self_eq_norm_sq] using h.symm

theorem kinetic_measurable (p : LHPath (euclidean d) ν a) :
    AEStronglyMeasurable (fun t => ‖p.1 t‖^2)
      (volume.restrict (Ici (0:ℝ))) := by
  have h := (p.2.measurableRaw.norm.pow 2).integral_prod_right'
  apply h.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))]
    with t ht
  change (∫ x : Vec d, ‖p.2.raw t x‖^2) = ‖p.1 t‖^2
  rw [← kinetic_readout (p.1 t)]
  apply integral_congr_ae
  filter_upwards [p.2.represents t ht] with x hx
  rw [hx]

theorem kinetic_cap (p : LHPath (euclidean d) ν a) (hν : 0 < ν)
    {t : ℝ} (ht : 0 ≤ t) : ‖p.1 t‖^2 ≤ ‖a‖^2 := by
  have hg : 0 ≤ ∫ r in Icc (0:ℝ) t, dissip (euclidean d) p.2.grad r :=
    integral_nonneg (fun _ => integral_nonneg (fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h := p.2.energy t ht
  linarith only [h,mul_nonneg (show 0 ≤ 2*ν by positivity) hg]

theorem kinetic_window_integrable (p : LHPath (euclidean d) ν a)
    (hν : 0 < ν) {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun t => ‖p.1 t‖^2) (window S) := by
  have sub : window S ⊆ Ici (0:ℝ) := fun _ h => hS.trans h.1
  have hm := (kinetic_measurable p).mono_measure (Measure.restrict_mono sub le_rfl)
  have hc : IntegrableOn (fun _ : ℝ => ‖a‖^2) (window S) := by
    unfold window
    exact integrableOn_const (by simp)
  apply hc.mono' hm
  filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
    with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact kinetic_cap p hν (sub ht)

def euclideanDefect (q : ℕ) (S : ℝ) (p : LHPath (euclidean d) ν a) : ℝ :=
  (∫ t in window S,rate q S t*‖p.1 t‖^2)-
    ‖p.1 (S+1)‖^2-
      2*ν*(∫ t in window S,weight q S t*dissip (euclidean d) p.2.grad t)

/-- The actual weighted kinetic defect is nonnegative on every
nonnegative unit window. The scalar time proof is reused from O2
on the genuine Euclidean kinetic trace and weak dissipation. -/
theorem euclideanDefect_nonneg (p : LHPath (euclidean d) ν a)
    (hν : 0 < ν) (q : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    0 ≤ euclideanDefect q S p := by
  have sub : window S ⊆ Icc (0:ℝ) (S+1) :=
    fun _ h => ⟨hS.trans h.1,h.2⟩
  have sub0 : window S ⊆ Ici (0:ℝ) := fun t h => (sub h).1
  have hT : 0 ≤ S+1 := by linarith
  have hg := (p.2.finiteDissipation (S+1) hT).mono_set sub
  have later : ∀ᵐ t ∂volume.restrict (window S),
      ‖p.1 (S+1)‖^2+2*ν*(∫ r in Icc t (S+1),dissip (euclidean d) p.2.grad r) ≤
        ‖p.1 t‖^2 := by
    filter_upwards [p.2.laterEnergy.filter_mono
      (ae_mono (Measure.restrict_mono sub0 le_rfl)),
      ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht htI
    exact ht (S+1) htI.2
  have h := weighted_later_energy q S ν (fun t => ‖p.1 t‖^2)
    (dissip (euclidean d) p.2.grad)
    (kinetic_window_integrable p hν hS) hg later
  unfold euclideanDefect
  linarith only [h]

end Kinetic

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

/-- Scalar weak identities on a dense set of genuine Hilbert test
directions determine the original Hilbert path at EVERY trace time.
The continuity hypothesis concerns only the scalar pairings, not
strong continuity of the full unfiltered velocity. -/
theorem primitive_of_dense_pairings (z f : ℝ → H)
    (D : Set H) (hD : Dense D) {T : ℝ} (hT : 0 < T)
    (hf : IntegrableOn f (Icc (0:ℝ) T))
    (hcont : ∀ v ∈ D, ContinuousOn (fun t => ⟪v,z t⟫_ℝ) (Icc 0 T))
    (hweak : ∀ v ∈ D, WeakTime.WeakDerivativeOn T
      (fun t => ⟪v,z t⟫_ℝ) (fun t => ⟪v,f t⟫_ℝ)) :
    EqOn z (fun t => z 0+∫ r in 0..t, f r) (Icc 0 T) := by
  intro t ht
  let y := z 0+∫ r in 0..t, f r
  let h := z t-y
  have he (v : H) (hv : v ∈ D) : ⟪v,h⟫_ℝ=0 := by
    have hi : IntegrableOn (fun r => ⟪v,f r⟫_ℝ) (Icc (0:ℝ) T) :=
      (innerSL ℝ v).integrable_comp hf
    have H := O3MomentumLocalization.boundary_pairing hT
      (fun r => ⟪v,z r⟫_ℝ) (fun r => ⟪v,f r⟫_ℝ)
      (hcont v hv) hi (hweak v hv) le_rfl ht.1 ht.2
    have hfi := hf.mono_set (Icc_subset_Icc_right ht.2)
    have hc := (innerSL ℝ v).integral_comp_comm hfi
    change (∫ r in Icc (0:ℝ) t,⟪v,f r⟫_ℝ) =
      ⟪v,∫ r in Icc (0:ℝ) t,f r⟫_ℝ at hc
    change ⟪v,z t-(z 0+∫ r in 0..t,f r)⟫_ℝ=0
    rw [inner_sub_right,inner_add_right,intervalIntegral.integral_of_le ht.1,
      ← integral_Icc_eq_integral_Ioc,← hc,H]
    ring
  let C : Set H := {v | ⟪v,h⟫_ℝ=0}
  have closed : IsClosed C := by
    change IsClosed {v : H | ⟪v,h⟫_ℝ=0}
    exact isClosed_eq (by fun_prop) continuous_const
  have sub : D ⊆ C := fun v hv => he v hv
  have hh : h ∈ C := closed.closure_subset sub (hD h)
  change ⟪h,h⟫_ℝ=0 at hh
  rw [real_inner_self_eq_norm_sq] at hh
  have hn : ‖h‖=0 := by nlinarith only [hh,norm_nonneg h]
  have hz : h=0 := norm_eq_zero.mp hn
  exact sub_eq_zero.mp hz

/-- The receiving energy identity is on the genuine Bochner
primitive of the band path. In particular no regularity of the
unfiltered physical kinetic energy is used here. -/
theorem weighted_hilbert_primitive (q : ℕ) (S : ℝ) (hS : 0 ≤ S)
    (z f : ℝ → H) (hf : IntegrableOn f (Icc (0:ℝ) (S+1)))
    (primitive : EqOn z (fun t => z 0+∫ r in 0..t,f r)
      (Icc 0 (S+1))) :
    ‖z (S+1)‖^2 =
      (∫ t in window S,rate q S t*‖z t‖^2)+
        (∫ t in window S,weight q S t*(2*⟪z t,f t⟫_ℝ)) := by
  have hT : 0 < S+1 := by linarith
  have hs : S ≤ S+1 := by linarith
  have sub : window S ⊆ Icc (0:ℝ) (S+1) :=
    fun _ h => ⟨hS.trans h.1,h.2⟩
  let y (t : ℝ) := z 0+∫ r in 0..t,f r
  have hfi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).2 hf
  have hac : AbsolutelyContinuousOnInterval y 0 (S+1) :=
    (contDiffOn_const (n:=1)).absolutelyContinuousOnInterval.fun_add
      (StokesBand.ac_integral hfi)
  have hyc : ContinuousOn y (Icc (0:ℝ) (S+1)) := by
    simpa only [uIcc_of_le hT.le] using hac.continuousOn
  have hzc : ContinuousOn z (window S) :=
    (hyc.mono sub).congr (fun t ht => primitive (sub ht))
  have hR : IntegrableOn (fun t => rate q S t*‖z t‖^2) (window S) :=
    ((rate_continuous q S).continuousOn.mul (hzc.norm.pow 2)).integrableOn_Icc
  have hfW := hf.mono_set sub
  have hzi := hzc.integrableOn_Icc
  have hWork : IntegrableOn (fun t => 2*⟪z t,f t⟫_ℝ) (window S) := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s:=Icc S (S+1)) hzc
    apply (hfW.norm.const_mul (2*max 0 C)).mono'
      (aestronglyMeasurable_const.mul (hzi.aestronglyMeasurable.inner
        hfW.aestronglyMeasurable))
    filter_upwards [ae_restrict_mem (show MeasurableSet (window S) from measurableSet_Icc)]
      with t ht
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc
      _ ≤ 2*(‖z t‖*‖f t‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by norm_num)
      _ ≤ 2*(max 0 C*‖f t‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ((hC t ht).trans (le_max_right _ _)) (norm_nonneg _))
          (by norm_num)
      _ = _ := by ring
  have hW : IntegrableOn (fun t => weight q S t*(2*⟪z t,f t⟫_ℝ)) (window S) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs).1
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hs).2 hWork).continuousOn_mul
        (weight_continuous q S).continuousOn)
  let A (t : ℝ) := weight q S t*‖y t‖^2
  have hsq : AbsolutelyContinuousOnInterval (fun t => ‖y t‖^2) 0 (S+1) := by
    simpa only [real_inner_self_eq_norm_sq] using
      (StokesBand.ac_bilinear (innerSL ℝ) hac hac)
  have hw : ContDiff ℝ 1 (weight q S) := by
    unfold weight O2PeriodicSignedWork.momentWeight
    fun_prop
  have hAc : AbsolutelyContinuousOnInterval A 0 (S+1) :=
    StokesBand.ac_bilinear (ContinuousLinearMap.mul ℝ ℝ)
      hw.contDiffOn.absolutelyContinuousOnInterval hsq
  have hAw : AbsolutelyContinuousOnInterval A S (S+1) := by
    apply hAc.mono
    rw [uIcc_of_le hs,uIcc_of_le hT.le]
    exact sub
  have hstart : A S=0 := by simp [A,weight_left]
  have hend : A (S+1)=‖z (S+1)‖^2 := by
    have hy : z (S+1)=y (S+1) :=
      primitive (show S+1 ∈ Icc 0 (S+1) from ⟨hT.le,le_rfl⟩)
    simp [A,weight_right,← hy]
  have hder : (∫ t in S..S+1,deriv A t) =
      ∫ t in S..S+1,rate q S t*‖z t‖^2+
        weight q S t*(2*⟪z t,f t⟫_ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hfi.ae_hasDerivAt_integral] with t ht hmem
    have htI : t ∈ Icc S (S+1) := (uIcc_of_le hs) ▸ (uIoc_subset_uIcc hmem)
    have ht0 : t ∈ Icc 0 (S+1) := sub htI
    have hy : HasDerivAt y (f t) t :=
      (ht ((uIcc_of_le hT.le).symm ▸ ht0) 0 left_mem_uIcc).const_add (z 0)
    have H := (weight_derivative q S t).mul hy.norm_sq
    change HasDerivAt A _ t at H
    rw [H.deriv,← primitive ht0]
    ring
  have hFTC := hAw.integral_deriv_eq_sub
  rw [hder,hstart,sub_zero,hend,intervalIntegral.integral_of_le hs,
    ← integral_Icc_eq_integral_Ioc] at hFTC
  rw [integral_add hR hW] at hFTC
  exact hFTC.symm

/-- Receiver combining the dense scalar time identities with the
weighted energy law. No extra Hilbert primitive hypothesis is needed. -/
theorem weighted_hilbert_of_dense_pairings (q : ℕ) (S : ℝ)
    (hS : 0 ≤ S) (z f : ℝ → H) (D : Set H) (hD : Dense D)
    (hf : IntegrableOn f (Icc (0:ℝ) (S+1)))
    (hcont : ∀ v ∈ D, ContinuousOn (fun t => ⟪v,z t⟫_ℝ) (Icc 0 (S+1)))
    (hweak : ∀ v ∈ D, WeakTime.WeakDerivativeOn (S+1)
      (fun t => ⟪v,z t⟫_ℝ) (fun t => ⟪v,f t⟫_ℝ)) :
    ‖z (S+1)‖^2 =
      (∫ t in window S,rate q S t*‖z t‖^2)+
        (∫ t in window S,weight q S t*(2*⟪z t,f t⟫_ℝ)) :=
  weighted_hilbert_primitive q S hS z f hf
    (primitive_of_dense_pairings z f D hD (by linarith) hf hcont hweak)

end Hilbert

#check @euclideanDefect_nonneg
#check @primitive_of_dense_pairings
#check @weighted_hilbert_of_dense_pairings

end
end AttackOnStokes.Bridges.QFAAdmissionWeightedBandEnergy
