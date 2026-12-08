import FRONTDOOR_SPECIALISATION_2.AX_DIRICHLET_SHIFT_LEADING_COEFFICIENT.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY.SUB_PACKAGE_MAIN
import FRONTDOOR_SPECIALISATION_2.AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE.SUB_PACKAGE_MAIN
import Frontdoor.DenominatorEdge
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! AX06 supplication 01: actual affine difference and its summable majorant.
Initial proof-bearing source candidate; not natively elaborated. -/

noncomputable section
open scoped BigOperators
namespace NumberTheory.FrontdoorSpecialisation2

/-- The nonconstant affine combination of the deformed Dirichlet L-series. -/
noncomputable def dirichletAffineValue
    (b : ℕ) (σ : ℝ) (g : DirichletLIndex →₀ ℂ)
    (c : FrontdoorCode b σ) : ℂ :=
  g.sum (fun i z => z * dirichletLSeries b σ c i)

/-- The intermediate complex affine-fiber contract. -/
def DirichletAffineFiniteRelationFibers (b : ℕ) (σ : ℝ) : Prop :=
  ∀ g : DirichletLIndex →₀ ℂ, g ≠ 0 →
    ∀ β : ℂ,
      {c : FrontdoorCode b σ | dirichletAffineValue b σ g c = β}.Finite

/-- Subtract after casting: natural truncated subtraction would be wrong. -/
def ax06SignedDigit {b : ℕ} {σ : ℝ} (c d : FrontdoorCode b σ) (n : ℕ) : ℝ :=
  (d.1 n : ℝ) - (c.1 n : ℝ)

def ax06DifferenceTerm {b : ℕ} {σ : ℝ} (g : DirichletLIndex →₀ ℂ)
    (c d : FrontdoorCode b σ) (n : ℕ) : ℂ :=
  ((ax06SignedDigit c d n : ℂ) / (NumberTheory.Frontdoor.denom b (n + 1) : ℂ)) *
    relationShift g (n + 1)

theorem ax06_relationBound_nonneg (g : DirichletLIndex →₀ ℂ) :
    0 ≤ relationBound g := by
  classical
  unfold relationBound Finsupp.sum
  apply mul_nonneg
  · unfold dirichletLBound
    exact tsum_nonneg (fun _ => by positivity)
  · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem ax06_relationShift_norm_le
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (g : DirichletLIndex →₀ ℂ) (r : ℕ) :
    ‖relationShift g r‖ ≤ relationBound g := by
  classical
  unfold relationShift relationBound Finsupp.sum
  calc
    ‖∑ i ∈ g.support, g i * dirichletLValue i r‖ ≤
        ∑ i ∈ g.support, ‖g i * dirichletLValue i r‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ g.support, dirichletLBound * ‖g i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, mul_comm dirichletLBound]
      exact mul_le_mul_of_nonneg_left (h04.uniform_bound i r) (norm_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem ax06_signedDigit_abs_le {b : ℕ} {σ : ℝ}
    (c d : FrontdoorCode b σ) (n : ℕ) :
    |ax06SignedDigit c d n| ≤ (NumberTheory.Frontdoor.alphabet b σ n : ℝ) := by
  have hc : (c.1 n : ℝ) ≤ (NumberTheory.Frontdoor.alphabet b σ n : ℝ) := by
    exact_mod_cast (c.2 n).2
  have hd : (d.1 n : ℝ) ≤ (NumberTheory.Frontdoor.alphabet b σ n : ℝ) := by
    exact_mod_cast (d.2 n).2
  have hc0 : (0 : ℝ) ≤ (c.1 n : ℝ) := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) ≤ (d.1 n : ℝ) := Nat.cast_nonneg _
  unfold ax06SignedDigit
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem ax06_signedDigit_abs_ge_one {b : ℕ} {σ : ℝ}
    (c d : FrontdoorCode b σ) (n : ℕ) (hne : c.1 n ≠ d.1 n) :
    1 ≤ |ax06SignedDigit c d n| := by
  unfold ax06SignedDigit
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : (c.1 n : ℝ) + 1 ≤ (d.1 n : ℝ) := by
      exact_mod_cast (show c.1 n + 1 ≤ d.1 n by omega)
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hh : (d.1 n : ℝ) + 1 ≤ (c.1 n : ℝ) := by
      exact_mod_cast (show d.1 n + 1 ≤ c.1 n by omega)
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem ax06_differenceTerm_norm {b : ℕ} {σ : ℝ}
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) (n : ℕ) :
    ‖ax06DifferenceTerm g c d n‖ =
      |ax06SignedDigit c d n| / (NumberTheory.Frontdoor.denom b (n + 1) : ℝ) *
        ‖relationShift g (n + 1)‖ := by
  simp only [ax06DifferenceTerm, norm_mul, norm_div, Complex.norm_real,
    Complex.norm_natCast, Real.norm_eq_abs]

theorem ax06_differenceTerm_majorant {b : ℕ} {σ : ℝ}
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) (n : ℕ) :
    ‖ax06DifferenceTerm g c d n‖ ≤ relationBound g * maximalDigitTerm b σ n := by
  rw [ax06_differenceTerm_norm]
  unfold maximalDigitTerm
  calc
    _ ≤ ((NumberTheory.Frontdoor.alphabet b σ n : ℝ) /
          (NumberTheory.Frontdoor.denom b (n + 1) : ℝ)) * relationBound g := by
      apply mul_le_mul
      · exact div_le_div_of_nonneg_right (ax06_signedDigit_abs_le c d n)
          (NumberTheory.Frontdoor.denom_cast_positive b (n + 1)).le
      · exact ax06_relationShift_norm_le h04 g (n + 1)
      · exact norm_nonneg _
      · exact div_nonneg (Nat.cast_nonneg _)
          (NumberTheory.Frontdoor.denom_cast_positive b (n + 1)).le
    _ = _ := mul_comm _ _

theorem ax06_differenceTerm_summable {b : ℕ} {σ : ℝ}
    (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (h05 : AX_FRONTDOOR_SUPERLACUNARY_DOMINANCE)
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) :
    Summable (ax06DifferenceTerm g c d) := by
  exact ((h05.maximalSummable b σ hb hs ht).mul_left (relationBound g)).of_norm_bounded
    (ax06_differenceTerm_majorant h04 g c d)

/-- Exchange only the finite coefficient sum with genuine convergent series. -/
theorem ax06_affine_difference_eq_tsum {b : ℕ} {σ : ℝ}
    (hb : 2 ≤ b) (hs : 0 < σ) (ht : σ < 1)
    (h04 : AX_FRONTDOOR_DIRICHLET_ABSOLUTE_SUMMABILITY)
    (g : DirichletLIndex →₀ ℂ) (c d : FrontdoorCode b σ) :
    dirichletAffineValue b σ g d - dirichletAffineValue b σ g c =
      ∑' n : ℕ, ax06DifferenceTerm g c d n := by
  classical
  have hh : ∀ i ∈ g.support, HasSum
      (fun n : ℕ => g i * (dirichletLTerm b σ d i n - dirichletLTerm b σ c i n))
      (g i * ((∑' n : ℕ, dirichletLTerm b σ d i n) -
        ∑' n : ℕ, dirichletLTerm b σ c i n)) := by
    intro i hi
    exact (((h04.summable b σ hb hs ht d i).hasSum.sub
      (h04.summable b σ hb hs ht c i).hasSum)).mul_left (g i)
  have hsum := hasSum_sum (s := g.support) hh
  have hterm : (fun n : ℕ => ∑ i ∈ g.support,
      g i * (dirichletLTerm b σ d i n - dirichletLTerm b σ c i n)) =
      ax06DifferenceTerm g c d := by
    funext n
    unfold ax06DifferenceTerm relationShift Finsupp.sum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [dirichletLTerm, ax06SignedDigit, Complex.ofReal_sub, Complex.ofReal_natCast]
    ring
  have hval : (∑ i ∈ g.support, g i *
      ((∑' n : ℕ, dirichletLTerm b σ d i n) -
        ∑' n : ℕ, dirichletLTerm b σ c i n)) =
      dirichletAffineValue b σ g d - dirichletAffineValue b σ g c := by
    unfold dirichletAffineValue Finsupp.sum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    unfold dirichletLSeries
    ring
  rw [hterm, hval] at hsum
  exact hsum.tsum_eq.symm

end NumberTheory.FrontdoorSpecialisation2
