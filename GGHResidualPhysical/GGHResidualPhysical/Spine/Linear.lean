import GGHResidualPhysical.Spine.Segment

/-!
# BX04. Linear trace estimates and the induced bilinear load

Translate the segment to zero so the very same trace identity used in the
comparison proof applies to arbitrary linear initial data. The second input
is a continuous bilinear extension on H agreeing with the spatial graph on
strong diagonal data. No estimate for a solution operator is an input.
-/
noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  {s t : ℝ}

theorem load_integrable (hst : s ≤ t) (g : Load Z s t) :
    IntervalIntegrable (fun x => ‖g x‖^2) volume s t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g))

namespace Scale
variable {X : Scale S H W Z}

/-- A strong realization for each linear solve and the pasting assertion
on the restricted class of left traces. Both equations are linear on the
new segment. The pasting assertion needs no convection evaluation there. -/
structure TailSolver (X : Scale S H W Z) (s t : ℝ) where
  L : (H × Load Z s t) →ₗ[ℝ] C(Icc s t, H)
  realize : ∀ (p : H) (g : Load Z s t), ∃ v : Trace H, X.Strong (t-s) v ∧ v.u 0 = p ∧
    (∀ x : Icc s t, v.u (x.val - s) = L (p,g) x) ∧
    ∀ᵐ y ∂volume.restrict (Ioc 0 (t-s)),
      deriv (X.chart.state v) y + X.graph.L (X.chart.high v y) = g (y+s)
  paste : ∀ a n i p, X.LeftTrace a n i s p → ∀ g : Load Z s t,
    ∃ v, X.chart.eligible t v ∧ X.chart.state v 0 = X.chart.embed a ∧
      (∀ x : Icc s t, v.u x = L (p,g) x) ∧
      (∀ᵐ x ∂volume.restrict (Ioc 0 s), X.D (X.chart.high v x) = X.chart.state v x ∧
        deriv (X.chart.state v) x + X.graph.L (X.chart.high v x) +
          X.B (X.chart.high v x) (X.chart.high v x) = windowForce n i x) ∧
      ∀ᵐ x ∂volume.restrict (Ioc s t), X.D (X.chart.high v x) = X.chart.state v x ∧
        deriv (X.chart.state v) x + X.graph.L (X.chart.high v x) = g x

theorem Forms.point_linear (F : Forms X) {du g : Z} {u : W}
    (he : du + X.graph.L u = g) :
    2 * F.pair du u ≤ 2 / X.ν * ‖g‖^2 := by
  have hd := F.dual (du + X.graph.L u) u
  rw [map_add, ContinuousLinearMap.add_apply, he] at hd
  have hi : 2 * F.pair du u + X.ν * ‖u‖^2 ≤ 2 * ‖g‖ * ‖u‖ := by
    linarith only [hd, F.elliptic u]
  exact (le_add_of_nonneg_right
    (mul_nonneg (half_pos X.positive).le (sq_nonneg ‖u‖))).trans
      (Stokes.bx04_absorb X.positive hi)

/-- Equation (9) in the actual sup norm. Each prefix integral is bounded
by the full squared norm of the load, with exact time translation. -/
theorem TailSolver.estimate (U : TailSolver X s t) (F : Forms X) (hst : s ≤ t)
    (p : H) (g : Load Z s t) : ‖U.L (p,g)‖ ≤ ‖p‖ + Stokes.coeff X.ν * ‖g‖ := by
  obtain ⟨v, hv, hp, hx, he⟩ := U.realize p g
  let f : ℝ → ℝ := fun y => ‖g (y+s)‖^2
  have hfi : IntervalIntegrable f volume 0 (t-s) := by
    simpa only [sub_self] using (load_integrable hst g).comp_add_right s
  have hfull : (∫ y in (0:ℝ)..(t-s), f y) = ‖g‖^2 := by
    unfold f
    rw [intervalIntegral.integral_comp_add_right (fun y => ‖g y‖^2) s,
      zero_add, sub_add_cancel, intervalIntegral.integral_of_le hst, load_sq]
  have hc := Stokes.coeff_pos X.positive
  apply (ContinuousMap.norm_le (U.L (p,g))
    (add_nonneg (norm_nonneg p) (mul_nonneg hc.le (norm_nonneg g)))).mpr
  intro x
  have h1 : 0 ≤ x.val - s := sub_nonneg.mpr x.property.1
  have h2 : x.val - s ≤ t-s := sub_le_sub_right x.property.2 _
  have hi : IntervalIntegrable f volume 0 (x.val-s) := by
    apply hfi.mono_set
    rw [uIcc_of_le h1, uIcc_of_le (sub_nonneg.mpr hst)]
    exact Icc_subset_Icc le_rfl h2
  have ho : volume.restrict (Ioc 0 (x.val-s)) ≤ volume.restrict (Ioc 0 (t-s)) :=
    Measure.restrict_mono (Ioc_subset_Ioc le_rfl h2) le_rfl
  have hu : v.Y (x.val-s) ≤ v.Y 0 + ∫ y in (0:ℝ)..(x.val-s), (2/X.ν) * f y := by
    apply (F.single _ v hv).le ⟨h1,h2⟩ (hi.const_mul _)
    filter_upwards [ae_mono ho he] with y hy
    exact F.point_linear hy
  have hm := intervalIntegral.integral_mono_interval le_rfl h1 h2
    (Eventually.of_forall (fun y => show 0 ≤ f y from sq_nonneg _)) hfi
  rw [hfull] at hm
  unfold Trace.Y at hu
  rw [hx x, hp, intervalIntegral.integral_const_mul] at hu
  apply Stokes.bx04_trace (w := 0) X.positive (norm_nonneg p) (norm_nonneg g)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero]
  exact hu.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm (div_nonneg two_pos.le X.positive.le)))

namespace LoadMap
variable (B : H →L[ℝ] H →L[ℝ] Z) (hst : s ≤ t)
  (v w : C(Icc s t, H))

def point (x : ℝ) : Z := B (v (projIcc s t hst x)) (w (projIcc s t hst x))

theorem point_bound (x : ℝ) : ‖point B hst v w x‖ ≤ ‖B‖ * ‖v‖ * ‖w‖ := by
  let y := projIcc s t hst x
  have hB : 0 ≤ ‖B‖ := by positivity
  exact (B.le_opNorm₂ (v y) (w y)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm y) hB)
      (w.norm_coe_le_norm y) (norm_nonneg (w y)) (mul_nonneg hB (norm_nonneg v)))

theorem point_mem : MemLp (point B hst v w) 2 (volume.restrict (Ioc s t)) := by
  have h : Continuous (point B hst v w) := by
    unfold point
    fun_prop
  exact MemLp.of_bound h.aestronglyMeasurable _ (Eventually.of_forall (point_bound B hst v w))

def load : Load Z s t := (point_mem B hst v w).toLp _

theorem coe_load : ⇑(load B hst v w) =ᵐ[volume.restrict (Ioc s t)] point B hst v w :=
  (point_mem B hst v w).coeFn_toLp

def bilinear : C(Icc s t, H) →ₗ[ℝ] C(Icc s t, H) →ₗ[ℝ] Load Z s t := by
  refine LinearMap.mk₂ ℝ (load B hst) ?_ ?_ ?_ ?_
  · intro u v w
    apply Lp.ext
    filter_upwards [coe_load B hst (u+v) w, coe_load B hst u w, coe_load B hst v w,
      Lp.coeFn_add (load B hst u w) (load B hst v w)] with x he hu hv ha
    rw [he, ha, Pi.add_apply, hu, hv]
    simp [point, map_add]
  · intro c v w
    apply Lp.ext
    filter_upwards [coe_load B hst (c • v) w, coe_load B hst v w,
      Lp.coeFn_smul c (load B hst v w)] with x he hv ha
    rw [he, ha, Pi.smul_apply, hv]
    simp [point, map_smul]
  · intro u v w
    apply Lp.ext
    filter_upwards [coe_load B hst u (v+w), coe_load B hst u v, coe_load B hst u w,
      Lp.coeFn_add (load B hst u v) (load B hst u w)] with x he hv hw ha
    rw [he, ha, Pi.add_apply, hv, hw]
    simp [point, map_add]
  · intro c v w
    apply Lp.ext
    filter_upwards [coe_load B hst v (c • w), coe_load B hst v w,
      Lp.coeFn_smul c (load B hst v w)] with x he hv ha
    rw [he, ha, Pi.smul_apply, hv]
    simp [point, map_smul]

theorem coe_bilinear :
    ⇑(bilinear B hst v w) =ᵐ[volume.restrict (Ioc s t)] point B hst v w :=
  coe_load B hst v w

/-- Integrating the uniform bound costs exactly a factor √(t−s). -/
theorem convection {K : ℝ} (hK : ‖B‖ ≤ K) :
    ‖bilinear B hst v w‖ ≤ K * Real.sqrt (t-s) * ‖v‖ * ‖w‖ := by
  let g := bilinear B hst v w
  have hB : 0 ≤ ‖B‖ := by positivity
  have hk : 0 ≤ K := hB.trans hK
  have hu : (∫ x in s..t, ‖g x‖^2) ≤ ∫ _x in s..t, (K * ‖v‖ * ‖w‖)^2 := by
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
    apply setIntegral_mono_ae_restrict (load_integrable hst g).1
      (integrable_const _)
    filter_upwards [coe_bilinear B hst v w] with x hx
    apply pow_le_pow_left₀ (norm_nonneg (g x))
    change ‖bilinear B hst v w x‖ ≤ _
    rw [hx]
    exact (point_bound B hst v w x).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (norm_nonneg v)) (norm_nonneg w))
  rw [intervalIntegral.integral_of_le hst, ← load_sq g, intervalIntegral.integral_const,
    smul_eq_mul] at hu
  have hr : 0 ≤ K * Real.sqrt (t-s) * ‖v‖ * ‖w‖ := by positivity
  apply (sq_le_sq₀ (norm_nonneg g) hr).mp
  refine hu.trans_eq ?_
  rw [mul_pow (K * Real.sqrt (t-s) * ‖v‖), mul_pow (K * Real.sqrt (t-s)),
    mul_pow K (Real.sqrt (t-s)), Real.sq_sqrt (sub_nonneg.mpr hst)]
  ring

end LoadMap

/-- The extension is required to agree with the graph only where both
representatives exist. It can act on all continuous H paths in the ball. -/
def TailSolver.segment (U : TailSolver X s t) (F : Forms X) (hst : s ≤ t)
    (B : H →L[ℝ] H →L[ℝ] Z) (hB : ∀ u p, X.D u = X.incl p → X.B u u = B p p)
    {K : ℝ} (hK : ‖B‖ ≤ K) : X.Segment K s t where
  L := U.L
  N := LoadMap.bilinear B hst
  estimate := U.estimate F hst
  convection := fun v w => LoadMap.convection B hst v w hK
  paste := by
    intro a n i p hleft g
    obtain ⟨v, hv, h0, hx, hold, hnew⟩ := U.paste a n i p hleft g
    refine ⟨v, hv, h0, hx, hold, ?_⟩
    filter_upwards [hnew, LoadMap.coe_bilinear B hst (U.L (p,g)) (U.L (p,g)),
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with x he hn hmem
    refine ⟨he.1, he.2, ?_⟩
    have hu : X.D (X.chart.high v x) = X.incl (v.u x) := he.1
    rw [hB _ _ hu, hn, LoadMap.point, projIcc_of_mem hst (Ioc_subset_Icc_self hmem)]
    have htrace : v.u x = U.L (p,g) ⟨x, Ioc_subset_Icc_self hmem⟩ :=
      hx ⟨x, Ioc_subset_Icc_self hmem⟩
    rw [htrace]

theorem linearTheory_of_tail (F : Forms X)
    (B : H →L[ℝ] H →L[ℝ] Z) (hB : ∀ u p, X.D u = X.incl p → X.B u u = B p p)
    (hU : ∀ s t : ℝ, 0 ≤ s → s < t → Nonempty (X.TailSolver s t)) :
    X.LinearTheory := by
  refine ⟨‖B‖ + 1, by positivity, ?_⟩
  intro s t hs hst
  obtain ⟨U⟩ := hU s t hs hst
  exact ⟨U.segment F hst.le B hB (le_add_of_nonneg_right zero_le_one)⟩

end Scale
end GGHResidualPhysical
end
