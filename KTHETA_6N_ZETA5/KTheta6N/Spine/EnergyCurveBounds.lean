import KTheta6N.Spine.MoEnergyAmend

/-!
# Explicit bounds for the actual compact-family comparison curves

First-round candidate. The proofs concern the exact curves in MoEnergyAmend;
no hypothesis is added to the custom-family root. Log-integrability and
almost-everywhere noncollision are NOT established in this file. No Lean has
been executed locally.
-/

open MeasureTheory
open scoped BigOperators

namespace KTheta.FirstEnergy
noncomputable section

set_option maxRecDepth 4096 in
/-- Every listed comparison radius is strictly positive. -/
theorem comparisonRadius_pos (j : Fin 10) :
    0 < MoEnergyAmend.comparisonRadius j := by
  fin_cases j <;> norm_num [MoEnergyAmend.comparisonRadius, Frontier.Arch.radii]

set_option maxRecDepth 4096 in
/-- The actual comparison weights, including the zero-weight component, are nonnegative. -/
theorem comparisonMass_nonneg (j : Fin 10) :
    0 ≤ MoEnergyAmend.comparisonMass j := by
  fin_cases j <;> norm_num [MoEnergyAmend.comparisonMass, Frontier.Arch.masses]

/-- The precise positive smoothing radius used in the finite-node argument. -/
def smoothingRadius (n : ℕ) : ℝ := (1 / (48 * (n : ℝ)))^2

theorem smoothingRadius_pos (n : ℕ) (hn : 0 < n) : 0 < smoothingRadius n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold smoothingRadius
  positivity

/-- An explicit common bound, including cases with no configuration nodes. -/
def curveBound (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) : ℝ :=
  (∑ i, (x i)^2) + (∑ j : Fin 10, (MoEnergyAmend.comparisonRadius j)^2) + |eps|

theorem curveBound_nonneg (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) :
    0 ≤ curveBound n x eps := by
  unfold curveBound
  have hx : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  have hr : 0 ≤ ∑ j : Fin 10, (MoEnergyAmend.comparisonRadius j)^2 :=
    Finset.sum_nonneg (fun j hj => sq_nonneg _)
  positivity

/-- This is a global bound in the angle, including all ten comparison curves. -/
theorem atomCurve_bound (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ)
    (k : Fin (6*n) ⊕ Fin 10) (θ : ℝ) :
    ‖MoEnergyAmend.atomCurve n x eps k θ‖ ≤ curveBound n x eps := by
  classical
  have hxsum : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  have hrsum : 0 ≤ ∑ j : Fin 10, (MoEnergyAmend.comparisonRadius j)^2 :=
    Finset.sum_nonneg (fun j hj => sq_nonneg _)
  cases k with
  | inl i =>
      have hi : (x i)^2 ≤ ∑ j, (x j)^2 := by
        exact Finset.single_le_sum (fun j hj => sq_nonneg (x j)) (Finset.mem_univ i)
      have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = (1 : ℝ) := by
        simpa using Complex.norm_exp_ofReal_mul_I θ
      have hnode : ‖((x i : ℂ)^2)‖ = (x i)^2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have heps : ‖(eps : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = |eps| := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp, mul_one]
      have hcalc : ‖((x i : ℂ)^2) + (eps : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤
          curveBound n x eps := by
        calc
          ‖((x i : ℂ)^2) + (eps : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤
              ‖((x i : ℂ)^2)‖ + ‖(eps : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ :=
            norm_add_le _ _
          _ = (x i)^2 + |eps| := by rw [hnode, heps]
          _ ≤ curveBound n x eps := by unfold curveBound; linarith
      simp only [MoEnergyAmend.atomCurve, Sum.elim_inl]
      try push_cast
      exact hcalc
  | inr j =>
      let r := MoEnergyAmend.comparisonRadius j
      have hj : r^2 ≤ ∑ q : Fin 10, (MoEnergyAmend.comparisonRadius q)^2 := by
        have hnonneg : ∀ q ∈ (Finset.univ : Finset (Fin 10)),
            0 ≤ (MoEnergyAmend.comparisonRadius q)^2 := by
          intro q hq
          exact sq_nonneg (MoEnergyAmend.comparisonRadius q)
        exact Finset.single_le_sum hnonneg (Finset.mem_univ j)
      have hcos0 : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
      have hcos2 : 1 + Real.cos θ ≤ 2 := by linarith [Real.cos_le_one θ]
      have harg0 : 0 ≤ r^2 / 2 * (1 + Real.cos θ) := by positivity
      have harg : r^2 / 2 * (1 + Real.cos θ) ≤ r^2 := by
        have h := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hcos2)
        nlinarith
      change ‖((r^2 / 2 * (1 + Real.cos θ) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg harg0]
      unfold curveBound
      linarith [abs_nonneg eps]

/-- The boundedness premise in the audited energy inequality is now supplied. -/
theorem atomCurve_bounded (n : ℕ) (x : Fin (6*n) → ℝ) (eps : ℝ) :
    ∃ R : ℝ, ∀ k θ, ‖MoEnergyAmend.atomCurve n x eps k θ‖ ≤ R := by
  exact ⟨curveBound n x eps, atomCurve_bound n x eps⟩

end
end KTheta.FirstEnergy
