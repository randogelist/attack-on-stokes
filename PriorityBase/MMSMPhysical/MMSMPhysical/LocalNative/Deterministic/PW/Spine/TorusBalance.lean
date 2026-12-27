import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusPoisson
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.TorusForce

/-!
P05 and the mode comparison for P06. Subtract the equations in physical
space first. This cancels diffusion and convection and leaves a gradient.
Both tangent fields are transverse by their own native proofs. The scalar
comparison includes the zero mode and the initial right derivative.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set
open scoped ENNReal Interval ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore CXCore.HeatKernel Band
open AttackOnStokes.Bridges.D2_TORUS
variable {d : ℕ}

theorem torus_balance (hd : 2 ≤ d) (ν : MMSM.RealViscosity) (h : TorusForce d hd ν)
    {a : Physical.Field d} {u : Physical.Velocity d} {p : Periodic.Pressure d} {H : ℝ}
    (sol : Periodic.ClassicalOn ν.val a u p H) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) H)
    {z w : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (hw : w ∈ (lattice d).smoothCore) (he : twice (lattice d) w = timeRHS (TP d hd) ν z)
    (ex : torusVelocity z = u t) :
    p t = torusPressure (u t) ∧ ∀ (k : Mode d) (i : Fin d),
      haarCoefficient k (TorusDerivative.tangentMap sol ht i) = Physical.coeff (torusVelocity w) k i := by
  let q := torusPressure (u t)
  have hp : TorusPoisson.Smooth (p t) := by
    apply TorusPoisson.of_lift
    exact sol.smooth_pressure.comp_contDiff
      (show ContDiff ℝ ∞ (fun x : Periodic.Space d => (t,x)) from contDiff_const.prodMk contDiff_id)
      (fun x => ⟨ht,mem_univ x⟩)
  have hq : TorusPoisson.Smooth q := by
    unfold q
    rw [← ex]
    exact TorusPoisson.of_lift (pressure_smooth_lift hd hz)
  have hs : TorusPoisson.Smooth (q - p t) := by
    unfold TorusPoisson.Smooth at hp hq ⊢
    exact hq.sub hp
  have hm : (∫ x, (q - p t) x) = 0 := by
    have iq : Integrable q volume :=
      hq.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have ip : Integrable (p t) volume :=
      hp.cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [Pi.sub_apply]
    rw [integral_sub iq ip,sol.pressure_mean_zero t ht,sub_zero]
    exact torusMean (u t)
  have hw' : Periodic.Admissible (torusVelocity w) := (torusTransform d w hw).1
  let D (i : Fin d) : C(Periodic.Torus d, ℂ) :=
    TorusDerivative.tangentMap sol ht i - componentMap hw' i
  have hD (i : Fin d) (x : Periodic.Torus d) :
      D i x = (Periodic.coordinateDerivative (q - p t) i x : ℂ) := by
    have hpde := sol.equation t ht x i
    have hstatic := h z hz w hw he x i
    rw [ex] at hstatic
    rw [TorusPoisson.coordinate_sub hq hp,Complex.ofReal_sub]
    change (TorusDerivative.speed u t i x : ℂ) - (torusVelocity w x i : ℂ) = _
    have hreal : TorusDerivative.speed u t i x - torusVelocity w x i =
        Periodic.coordinateDerivative q i x - Periodic.coordinateDerivative (p t) i x := by
      unfold TorusDerivative.speed q
      linarith only [hpde,hstatic]
    exact_mod_cast hreal
  have hmode (k : Mode d) (i : Fin d) : haarCoefficient k (D i) =
      haarCoefficient k (TorusDerivative.tangentMap sol ht i) -
      Physical.coeff (torusVelocity w) k i := by
    have hc : haarCoefficient k (componentMap hw' i) = Physical.coeff (torusVelocity w) k i :=
      haarCoefficient_eq _ _
    unfold D
    rw [map_sub,hc]
  have htrans (k : Mode d) : ∑ i, (k i : ℂ) * haarCoefficient k (D i) = 0 := by
    simp only [hmode,mul_sub,Finset.sum_sub_distrib,TorusDerivative.transverse sol ht k,
      (physical_constrained hw').2.2.2 k,sub_zero]
  obtain ⟨hr,hcoeff⟩ := TorusPoisson.transverse_gradient hs hm D hD htrans
  refine ⟨(sub_eq_zero.mp hr).symm,?_⟩
  intro k i
  exact sub_eq_zero.mp ((hmode k i).symm.trans (hcoeff k i))

end MMSMPhysical.LocalNative.Deterministic.PW
end
