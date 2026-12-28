import GGHResidualPhysical.Spine.Stokes
import GGHResidualPhysical.Spine.Balances

noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

open scoped ENNReal RealInnerProductSpace
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

theorem force_mem (n : ℕ) (i : Option (ℝ → Z)) :
    MemLp (windowForce n i) 2 (volume.restrict (Ioc 0 (horizon n))) := by
  suffices hi : IntervalIntegrable (windowForce n i) volume 0 (horizon n) from
    (memLp_two_iff_integrable_sq_norm hi.1.aestronglyMeasurable).mpr (force_sq_int n i).1
  cases i with
  | none => exact intervalIntegrable_const
  | some r =>
    by_cases h : GoodInput r
    · have hmeas : AEStronglyMeasurable r (volume.restrict (Ioc 0 1)) :=
        h.1.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      have hr := (memLp_two_iff_integrable_sq_norm hmeas).mpr h.2.1
      have hir := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hr.integrable (by norm_num))
      have hi' : IntervalIntegrable (fun x => r (1-x)) volume 0 1 := by
        simpa only [sub_self, sub_zero] using (hir.comp_sub_left 1).symm
      let T := horizon n
      let g := fun x => evenPart r x + T⁻¹ • oddPart r x
      have hu : IntervalIntegrable g volume 0 1 :=
        ((hir.add hi').smul (1/2:ℝ)).add (((hir.sub hi').smul (1/2:ℝ)).smul T⁻¹)
      simp only [windowForce, clean, if_pos h, prescribed]
      change IntervalIntegrable (fun x => g (x / T)) volume 0 T
      simpa only [zero_div, one_div, inv_inv, div_eq_mul_inv, one_mul] using
        hu.comp_mul_right (c := T⁻¹)
    · simp only [windowForce, clean, if_neg h, prescribed]
      exact intervalIntegrable_const

abbrev Load (Z : Type) [NormedAddCommGroup Z] (s t : ℝ) :=
  Lp Z 2 (volume.restrict (Ioc s t))

theorem load_sq {s t : ℝ} (g : Load Z s t) :
    ‖g‖^2 = ∫ x in Ioc s t, ‖g x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- Every restricted right hand side is controlled by one full norm. -/
theorem restrict_load (n : ℕ) (i : Option (ℝ → Z)) {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ≤ horizon n) :
    ∃ g : Load Z s t, (g : ℝ → Z) =ᵐ[volume.restrict (Ioc s t)] windowForce n i ∧
      ‖g‖ ≤ ‖(force_mem n i).toLp (windowForce n i)‖ := by
  have hm : volume.restrict (Ioc s t) ≤ volume.restrict (Ioc 0 (horizon n)) :=
    Measure.restrict_mono (Ioc_subset_Ioc hs ht) le_rfl
  have hg := (force_mem n i).mono_measure hm
  refine ⟨hg.toLp _, hg.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono (force_mem n i).2.ne (eLpNorm_mono_measure _ hm)

section Segment
variable {S H W : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

namespace Scale
variable {X : Scale S H W Z} {s t : ℝ}

def LeftTrace (X : Scale S H W Z) (a : S) (n : ℕ) (i : Option (ℝ → Z))
    (s : ℝ) (p : H) : Prop :=
  (s = 0 ∧ p = X.data a) ∨ ∃ w, X.Lift a n s i w ∧ p = w.u s

/-- BX04. A linear Stokes solver with gluing to an existing left trace.
The right hand side g ranges over L² on the tail independently of the PDE.
The operator N represents the spatial bilinear map on continuous traces.
The pasting property only solves a linear equation on the new segment. -/
structure Segment (X : Scale S H W Z) (K s t : ℝ) where
  L : (H × Load Z s t) →ₗ[ℝ] C(Icc s t, H)
  N : C(Icc s t, H) →ₗ[ℝ] C(Icc s t, H) →ₗ[ℝ] Load Z s t
  estimate : ∀ p g, ‖L (p,g)‖ ≤ ‖p‖ + Stokes.coeff X.ν * ‖g‖
  convection : ∀ v w, ‖N v w‖ ≤ K * Real.sqrt (t-s) * ‖v‖ * ‖w‖
  paste : ∀ a n i p, X.LeftTrace a n i s p → ∀ g : Load Z s t,
    ∃ v, X.chart.eligible t v ∧ X.chart.state v 0 = X.chart.embed a ∧
      (∀ x : Icc s t, v.u x = L (p,g) x) ∧
      (∀ᵐ x ∂volume.restrict (Ioc 0 s), X.D (X.chart.high v x) = X.chart.state v x ∧
        deriv (X.chart.state v) x + X.graph.L (X.chart.high v x) +
          X.B (X.chart.high v x) (X.chart.high v x) = windowForce n i x) ∧
      ∀ᵐ x ∂volume.restrict (Ioc s t), X.D (X.chart.high v x) = X.chart.state v x ∧
        deriv (X.chart.state v) x + X.graph.L (X.chart.high v x) = g x ∧
        X.B (X.chart.high v x) (X.chart.high v x) = N (L (p,g)) (L (p,g)) x

def LinearTheory (X : Scale S H W Z) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ s t : ℝ, 0 ≤ s → s < t → Nonempty (X.Segment K s t)

/-- BX05. Only the linear problem is solved by the supplied operator.
The fixed point and nonlinear extension are derived here. -/
theorem localSteps_of_linear [CompleteSpace H] (R : X.LinearTheory) : X.LocalSteps := by
  obtain ⟨K, hK, seg⟩ := R
  intro a n i B
  let M := max ‖X.data a‖ (Real.sqrt B)
  let F := ‖(force_mem n i).toLp (windowForce n i)‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_left _ _)
  have hF : 0 ≤ F := norm_nonneg _
  refine ⟨Stokes.step X.ν K M F, Stokes.step_pos X.positive hK hM hF, ?_⟩
  intro s t hs hst ht hd hl
  obtain ⟨p, hp, hleft⟩ : ∃ p, ‖p‖ ≤ M ∧ X.LeftTrace a n i s p := by
    rcases hl with h | ⟨w, hw, hB⟩
    · exact ⟨X.data a, le_max_left _ _, Or.inl ⟨h, rfl⟩⟩
    · have hq := Real.sqrt_le_sqrt hB
      rw [Trace.Y, Real.sqrt_sq (norm_nonneg _)] at hq
      exact ⟨w.u s, hq.trans (le_max_right _ _), Or.inr ⟨w, hw, rfl⟩⟩
  obtain ⟨U⟩ := seg s t hs hst
  obtain ⟨f, he, hf⟩ := restrict_load n i hs ht
  have hstep : t - s ≤ Stokes.step X.ν K M F := by linarith only [hd]
  obtain ⟨u, hfix, _⟩ := Stokes.bx05_stokes U.L U.N p f X.positive hK hp hf
    (sub_pos.mpr hst) hstep U.estimate U.convection
  obtain ⟨v, hv, h0, _, hold, hnew⟩ := U.paste a n i p hleft (f - U.N u u)
  rw [hfix] at hnew
  have hright : ∀ᵐ x ∂volume.restrict (Ioc s t), X.D (X.chart.high v x) = X.chart.state v x ∧
        deriv (X.chart.state v) x + X.graph.L (X.chart.high v x) +
          X.B (X.chart.high v x) (X.chart.high v x) = windowForce n i x := by
    filter_upwards [hnew, he, Lp.coeFn_sub f (U.N u u)] with x hx hfx hsub
    refine ⟨hx.1, ?_⟩
    rw [hx.2.1, hx.2.2, hsub, Pi.sub_apply, sub_add_cancel, hfx]
  refine ⟨v, hs.trans_lt hst, ht, hv, h0, ?_⟩
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hold,
    (ae_restrict_iff' measurableSet_Ioc).mp hright] with x h₁ h₂ hx
  rcases le_or_gt x s with h | h
  · exact h₁ ⟨hx.1, h⟩
  · exact h₂ ⟨h, hx.2⟩

end Scale
end Segment
end GGHResidualPhysical
end
