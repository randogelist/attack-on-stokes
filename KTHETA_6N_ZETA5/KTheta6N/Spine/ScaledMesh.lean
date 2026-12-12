import KTheta6N.Spine.RLocal

/-!
Generic scaled monotone and step-function mesh estimates needed for the
middle-prime deficit comparison. This module gives genuine one-cut mesh
control and finite weighted error aggregation. It does not yet prove that
the frozen deficit has the necessary step decomposition, bound the final
partial mesh cell, or prove the middle-prime rate. No local Lean execution or
external theorem-level audit has been performed.
-/

open Finset MeasureTheory Set intervalIntegral
open scoped BigOperators
namespace KTheta.RateScaledMesh
noncomputable section

/-- A monotone function sampled on the p-mesh differs from p times its
integral by at most its full increment. -/
theorem monotone_scaled_mesh_error (f : ℝ → ℝ) (p m : ℕ) (hp : 0 < p)
    (hf : MonotoneOn f (Set.Icc 0 ((m:ℝ)/(p:ℝ)))) :
    0 ≤ (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), f u) -
        ∑ j ∈ Finset.range m, f ((j:ℝ)/(p:ℝ)) ∧
    (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), f u) -
        ∑ j ∈ Finset.range m, f ((j:ℝ)/(p:ℝ)) ≤
      f ((m:ℝ)/(p:ℝ)) - f 0 := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  let g : ℝ → ℝ := fun t => f (t/(p:ℝ))
  have hg : MonotoneOn g (Set.Icc 0 (m:ℝ)) := by
    intro a ha b hb hab
    dsimp [g]
    apply hf
    · constructor
      · exact div_nonneg ha.1 hpR.le
      · exact div_le_div_of_nonneg_right ha.2 hpR.le
    · constructor
      · exact div_nonneg hb.1 hpR.le
      · exact div_le_div_of_nonneg_right hb.2 hpR.le
    · exact div_le_div_of_nonneg_right hab hpR.le
  have h := RateLocal.monotone_integral_sub_left_sum g m hg
  have hsub := intervalIntegral.integral_comp_div f
    (a := (0:ℝ)) (b := (m:ℝ)) hpR.ne'
  simp only [zero_div] at hsub
  change (∫ t in (0:ℝ)..(m:ℝ), f (t/(p:ℝ))) =
    (p:ℝ) • (∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), f u) at hsub
  dsimp [g] at h
  rw [hsub] at h
  simpa only [smul_eq_mul, zero_div] using h

/-- The strict choice of a single threshold. -/
def step (c u : ℝ) : ℝ := if c < u then 1 else 0

/-- Each threshold step is monotone, with range contained in [0,1]. -/
theorem step_monotone (c : ℝ) : Monotone (step c) := by
  intro a b hab
  unfold step
  split_ifs with ha hb <;> norm_num at * <;> linarith

/-- One threshold contributes at most one unit to the scaled mesh error,
including when a jump lies exactly on a mesh point. -/
theorem step_mesh_error (c : ℝ) (p m : ℕ) (hp : 0 < p) :
    0 ≤ (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), step c u) -
        ∑ j ∈ Finset.range m, step c ((j:ℝ)/(p:ℝ)) ∧
    (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), step c u) -
        ∑ j ∈ Finset.range m, step c ((j:ℝ)/(p:ℝ)) ≤ 1 := by
  have h := monotone_scaled_mesh_error (step c) p m hp
    ((step_monotone c).monotoneOn _)
  have hrange : step c ((m:ℝ)/(p:ℝ)) - step c 0 ≤ 1 := by
    unfold step
    split_ifs <;> norm_num
  exact ⟨h.1, le_trans h.2 hrange⟩

/-- Weak threshold, permitting either actual floor convention at a jump. -/
def stepClosed (c u : ℝ) : ℝ := if c ≤ u then 1 else 0

theorem stepClosed_monotone (c : ℝ) : Monotone (stepClosed c) := by
  intro a b hab
  unfold stepClosed
  split_ifs with ha hb <;> norm_num at * <;> linarith

/-- The same one-unit mesh error for the weak threshold. -/
theorem stepClosed_mesh_error (c : ℝ) (p m : ℕ) (hp : 0 < p) :
    0 ≤ (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), stepClosed c u) -
        ∑ j ∈ Finset.range m, stepClosed c ((j:ℝ)/(p:ℝ)) ∧
    (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), stepClosed c u) -
        ∑ j ∈ Finset.range m, stepClosed c ((j:ℝ)/(p:ℝ)) ≤ 1 := by
  have h := monotone_scaled_mesh_error (stepClosed c) p m hp
    ((stepClosed_monotone c).monotoneOn _)
  have hrange : stepClosed c ((m:ℝ)/(p:ℝ)) - stepClosed c 0 ≤ 1 := by
    unfold stepClosed
    split_ifs <;> norm_num
  exact ⟨h.1, le_trans h.2 hrange⟩

/-- Finite aggregation of signed step errors. For two jumps the bound is
`|w₁| + |w₂|`; the theorem also supports additional isolated breakpoint
corrections. -/
theorem weighted_errors_bound {ι : Type*} (S : Finset ι) (w d : ι → ℝ)
    (hd : ∀ i ∈ S, 0 ≤ d i ∧ d i ≤ 1) :
    |∑ i ∈ S, w i * d i| ≤ ∑ i ∈ S, |w i| := by
  calc
    |∑ i ∈ S, w i * d i| ≤ ∑ i ∈ S, |w i * d i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, |w i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (hd i hi).1]
      nlinarith [abs_nonneg (w i), (hd i hi).2]

/-- A concrete two-jump step function, with arbitrary signed jumps. -/
def twoStep (a b d c e u : ℝ) : ℝ := a + b*step c u + d*step e u

/-- For any two-cut step function the exact scaled integral is approximated
by the left mesh within the sum of the absolute jump sizes. -/
theorem two_step_mesh_error (a b d c e : ℝ) (p m : ℕ) (hp : 0 < p) :
    |(p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), twoStep a b d c e u) -
        ∑ j ∈ Finset.range m, twoStep a b d c e ((j:ℝ)/(p:ℝ))| ≤
      |b| + |d| := by
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hc : IntervalIntegrable (step c) volume 0 ((m:ℝ)/(p:ℝ)) :=
    (step_monotone c).intervalIntegrable
  have he : IntervalIntegrable (step e) volume 0 ((m:ℝ)/(p:ℝ)) :=
    (step_monotone e).intervalIntegrable
  let ec : ℝ := (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), step c u) -
    ∑ j ∈ Finset.range m, step c ((j:ℝ)/(p:ℝ))
  let ee : ℝ := (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), step e u) -
    ∑ j ∈ Finset.range m, step e ((j:ℝ)/(p:ℝ))
  have hce : |ec| ≤ 1 := by
    have h := step_mesh_error c p m hp
    dsimp only [ec]
    exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have hee : |ee| ≤ 1 := by
    have h := step_mesh_error e p m hp
    dsimp only [ee]
    exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  have heq : (p:ℝ)*(∫ u in (0:ℝ)..((m:ℝ)/(p:ℝ)), twoStep a b d c e u) -
      ∑ j ∈ Finset.range m, twoStep a b d c e ((j:ℝ)/(p:ℝ)) = b*ec+d*ee := by
    dsimp [twoStep, ec, ee]
    rw [intervalIntegral.integral_add
        (intervalIntegrable_const.add (hc.const_mul b)) (he.const_mul d),
      intervalIntegral.integral_add intervalIntegrable_const (hc.const_mul b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    field_simp [hpR.ne'] <;> ring
  rw [heq]
  calc
    |b*ec+d*ee| ≤ |b*ec|+|d*ee| := by
      apply abs_le.mpr
      constructor
      · have hb := le_abs_self (-(b*ec))
        have hd := le_abs_self (-(d*ee))
        simp only [abs_neg] at hb hd
        linarith
      · linarith [le_abs_self (b*ec), le_abs_self (d*ee)]
    _ ≤ |b|+|d| := by
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg b, abs_nonneg d, abs_nonneg ec, abs_nonneg ee]

end
end KTheta.RateScaledMesh
