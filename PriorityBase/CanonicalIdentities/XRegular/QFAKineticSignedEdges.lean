import XRegular.QFAStressWorkEdges
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! C05: kinetic identity and signed cross-work cancellation.
The native mild residual has a genuine L²-time derivative. Apply the
scalar AC fundamental theorem to its squared kinetic norm, and use
the actual weak graph in the mixed residual. No regularity or
Leray--Hopf membership of the mild path is assumed. -/

namespace AttackOnStokes.QFAEquivalence3.BottomUp

open Set Filter MeasureTheory MethbokeAddon.QuasiFeffermanA
open QFA.Representation
open scoped ENNReal Interval Topology

noncomputable section

/-- Composition with the norm preserves absolute continuity, directly
from the definition and the reverse triangle inequality. -/
theorem ac_norm_of_ac {v : ℝ → SpatialL2} {T : ℝ}
    (h : AbsolutelyContinuousOnInterval v 0 T) :
    AbsolutelyContinuousOnInterval (fun t => ‖v t‖) 0 T := by
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := h ε hε
  refine ⟨δ,hδ,fun E hi hj => ?_⟩
  apply (Finset.sum_le_sum (fun i _ => ?_)).trans_lt (hh E hi hj)
  rw [Real.dist_eq,dist_eq_norm]
  exact abs_norm_sub_norm_le _ _

/-- Calibrate the actual restart convection from its existing a.e.
pointwise representative against the continuous H¹ trilinear form. -/
theorem mildConvection_pairing {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} (w : H1MildWindow hν d)
    {t : ℝ} (ht : t ∈ Ioc 0 w.duration) (z : PhysicalH1Sigma) :
    inner ℝ (restartConvection w.path w.path t) (z.val 0) =
      graphTransport (state w t) (state w t) z := by
  rw [graphTransport_eq,MeasureTheory.L2.inner_def]
  unfold transport
  apply integral_congr_ae
  have ht' : t ∈ Icc 0 w.duration := ⟨ht.1.le,ht.2⟩
  filter_upwards [restartConvection_ae w.path w.path ht] with x hx
  apply congrArg (fun a : Space => inner ℝ a (z.val 0 x))
  simpa only [state,restartWindowState,dif_pos ht'] using hx

/-- C05k: evaluate the mild residual on its own actual H¹ state.
The native compact-test cancellation extended in C05a removes the
convection term. Every positive prefix is covered, including its endpoint. -/
theorem kineticIdentity_of_density (g : TestGraphCalibration)
    (density : C01 g) {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) : KineticIdentity w := by
  obtain ⟨q,hq⟩ := edge_mild_rate w
  have hac := (h1_mild_window_strong_evolution w).1
  have hn := ac_norm_of_ac hac
  have hsq : AbsolutelyContinuousOnInterval (fun t => ‖w.velocity t‖^2)
      0 w.duration := by
    simpa only [pow_two] using hn.mul hn
  intro r hr
  have sub : Ioc (0 : ℝ) r ⊆ Ioc 0 w.duration :=
    Ioc_subset_Ioc le_rfl hr.2
  have hacr := hsq.mono (show uIcc (0 : ℝ) r ⊆ uIcc 0 w.duration by
    rw [uIcc_of_le hr.1.le,uIcc_of_le w.duration_pos.le]
    exact Icc_subset_Icc le_rfl hr.2)
  have fte := hacr.integral_deriv_eq_sub
  have point : ∀ᵐ t ∂volume.restrict (Ioc 0 r),
      deriv (fun s => ‖w.velocity s‖^2) t =
        -(2*ν)*gradientEnergy (grad w t) := by
    have H := ae_restrict_of_ae_restrict_of_subset sub hq.2.2
    filter_upwards [H,ae_restrict_mem measurableSet_Ioc] with t ht ht0
    have htT := sub ht0
    have ht' : t ∈ Icc 0 w.duration := ⟨htT.1.le,htT.2⟩
    have res := ht.2 (state w t)
    rw [mildConvection_pairing w htT,
      graphTransport_self_cancel g density] at res
    have res' : inner ℝ (q t) (vel w t) + 0 +
        ν * gradientEnergy (grad w t) = 0 := by
      simpa only [vel,grad,state,restartWindowState,dif_pos ht',
        projIcc_of_mem _ ht',gradientEnergy,real_inner_self_eq_norm_sq] using res
    rw [ht.1.norm_sq.deriv,← state_velocity_eq w ht',real_inner_comm (vel w t) (q t)]
    nlinarith only [res']
  have eqI : (∫ t in (0 : ℝ)..r, deriv (fun s => ‖w.velocity s‖^2) t) =
      -(2*ν)*(∫ t in (0 : ℝ)..r, gradientEnergy (grad w t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hr.1.le]
    exact point
  rw [eqI,← state_velocity_eq w ⟨hr.1.le,hr.2⟩,
    ← state_velocity_eq w ⟨le_rfl,w.duration_pos.le⟩] at fte
  have hz : vel w 0 = d.val 0 := congrArg (fun x : PhysicalH1Sigma => x.val 0)
    (state_initial w)
  rw [hz] at fte
  unfold velocityEnergy
  linarith only [fte]

theorem edge_C05Kinetic (g : TestGraphCalibration) :
    C01 g → C05Kinetic := by
  intro density ν hν d w
  exact kineticIdentity_of_density g density w

/-- At each positive time the exact restart transport pairing is the
trilinear form of the graph difference. The weak graph's kinetic
readout is the only equality needed here. -/
theorem restartPairing_graph_difference {ν : ℝ} {hν : 0 < ν}
    {d : PhysicalH1Sigma} (w : H1MildWindow hν d)
    {u : Velocity} {t : ℝ} (ht : t ∈ Ioc 0 w.duration)
    (b : PhysicalH1Sigma) (hb : b.val 0 = u t) :
    restartTransportPairing w.path (fun s => u s - vel w s) t =
      graphTransport (b-state w t) (state w t) (b-state w t) := by
  have eq : (b-state w t).val 0 = u t-vel w t := by
    change b.val 0 - (state w t).val 0 = _
    rw [hb]
  rw [graphTransport_eq,eq,restartTransportPairing,dif_pos ht]
  simp only [transport,grad,state,restartWindowState,
    dif_pos (show t ∈ Icc 0 w.duration from ⟨ht.1.le,ht.2⟩)]

/-- C05s: on a common a.e. time set evaluate the exact mild residual
against the original weak graph. The original gradient is retained,
not replaced at exceptional times. -/
theorem signed_work_pointwise (g : TestGraphCalibration) (density : C01 g)
    {ν : ℝ} {hν : 0 < ν} {d : PhysicalH1Sigma}
    (w : H1MildWindow hν d) {q : ℝ → SpatialL2} (hq : MildRate w q)
    {u : Velocity} {G : WeakGradient} (hu : LerayHopf ν (d.val 0) u G) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 w.duration),
      inner ℝ (u t) (q t) + transport (u t) (grad w t) (u t) -
        ν * mixedGradient w G t =
      restartTransportPairing w.path (fun s => u s - vel w s) t -
        2*ν*mixedGradient w G t := by
  obtain ⟨_,b,_,hrep⟩ := weak_window_energy_classes hν.le w.duration_pos hu
  filter_upwards [hq.2.2,hrep,ae_restrict_mem measurableSet_Ioc]
    with t ht hb htT
  have ht' : t ∈ Icc 0 w.duration := ⟨htT.1.le,htT.2⟩
  have res := ht.2 (b t)
  rw [mildConvection_pairing w htT,hb.1] at res
  have res' : inner ℝ (q t) (u t) +
      graphTransport (state w t) (state w t) (b t) +
        ν * mixedGradient w G t = 0 := by
    simpa only [mixedGradient,grad,state,restartWindowState,
      dif_pos ht',projIcc_of_mem _ ht',hb.2] using res
  have conv : transport (u t) (grad w t) (u t) =
      graphTransport (b t) (state w t) (b t) := by
    rw [graphTransport_eq,hb.1]
    rfl
  have rel := graphTransport_relative g density (b t) (state w t)
  rw [restartPairing_graph_difference w htT (b t) hb.1,conv,
    real_inner_comm (u t) (q t)]
  linarith only [res',rel]

/-- Integrate the signed pointwise cancellation with the integrability
already furnished by C04. The relative transport is integrable because
it equals the integrable actual work plus the viscous cross term a.e. -/
theorem edge_C05Signed (g : TestGraphCalibration) : C01 g → C05Signed := by
  intro density ν hν d w q hq u G hu hi cross r hr
  let μ : Measure ℝ := volume.restrict (Ioc 0 r)
  have sub : Ioc (0 : ℝ) r ⊆ Ioc 0 w.duration :=
    Ioc_subset_Ioc le_rfl hr.2
  have isub : uIcc (0 : ℝ) r ⊆ uIcc 0 w.duration := by
    rw [uIcc_of_le hr.1.le,uIcc_of_le w.duration_pos.le]
    exact Icc_subset_Icc le_rfl hr.2
  have hM : IntervalIntegrable (mixedGradient w G) volume 0 r :=
    hi.2.2.mono_set isub
  have hA : IntervalIntegrable (fun t => inner ℝ (u t) (q t) +
      transport (u t) (grad w t) (u t) - ν*mixedGradient w G t)
      volume 0 r :=
    ((hi.1.mono_set isub).add (hi.2.1.mono_set isub)).sub (hM.const_mul ν)
  have point := ae_restrict_of_ae_restrict_of_subset sub
    (signed_work_pointwise g density w hq hu)
  have hR : IntervalIntegrable
      (restartTransportPairing w.path (fun s => u s - vel w s)) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le]
    have h := hA.1.add (hM.const_mul (2*ν)).1
    apply h.congr
    filter_upwards [point] with t ht
    dsimp only [Pi.add_apply]
    linarith only [ht]
  have integralEq : actualWork w q u G r =
      (∫ t in (0 : ℝ)..r, restartTransportPairing w.path (fun s => u s-vel w s) t) -
        2*ν*(∫ t in (0 : ℝ)..r, mixedGradient w G t) := by
    unfold actualWork
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hR (hM.const_mul (2*ν))]
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hr.1.le]
    exact point
  have H := cross r hr
  have hz : vel w 0 = d.val 0 := congrArg (fun x : PhysicalH1Sigma => x.val 0)
    (state_initial w)
  rw [hz,real_inner_self_eq_norm_sq,integralEq] at H
  exact H

end
end AttackOnStokes.QFAEquivalence3.BottomUp
