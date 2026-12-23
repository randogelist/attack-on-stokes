import RHRedWeakPNT.M40.Bridge

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace GPArithmetic.M40.BridgeDraft
open GPArithmetic.M149 GPArithmetic.M40.RR

open MeasureTheory

/-- One compact convergence argument for the three moment profiles. -/
theorem profile_sum {ι : Type} [Countable ι] (g : ι → ℝ → ℝ) (v : ι → ℝ)
    (hc : ∀ i, ContinuousOn (g i) (Set.Icc 0 1)) (hv : Summable v)
    (hb : ∀ i x, x ∈ Set.Icc (0:ℝ) 1 → ‖g i x‖ ≤ v i) :
    ContinuousOn (fun x => ∑' i, g i x) (Set.Icc 0 1) ∧
    ∀ n : ℕ, HasSum (fun i => moment (g i) n) (moment (fun x => ∑' i, g i x) n) := by
  refine ⟨continuousOn_tsum hc hv hb, ?_⟩
  intro n
  let F (i : ι) (x : ℝ) := x^n * g i x
  have hc' (i : ι) : ContinuousOn (F i) (Set.Icc 0 1) :=
    (continuous_id.pow n).continuousOn.mul (hc i)
  unfold moment
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (F := F)
    (fun i _ => v i) ?_ ?_ (Filter.Eventually.of_forall fun _ _ => hv)
    intervalIntegrable_const ?_
  · intro i
    rw [Set.uIoc_of_le zero_le_one]
    exact ((hc' i).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro i
    refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    unfold F
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1.le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2)).trans
      (hb i x ⟨hx.1.le,hx.2⟩)
  · refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le zero_le_one] at hx
    have h : Summable (fun i => g i x) :=
      Summable.of_norm_bounded hv (fun i => hb i x ⟨hx.1.le,hx.2⟩)
    exact h.hasSum.mul_left (x^n)

#print axioms profile_sum

end GPArithmetic.M40.BridgeDraft
end
