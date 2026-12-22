import URHConditional.Spine.S01.SignStarts.main
import URHFive.main
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The S01 hard predicate and both URHFive certificate forms on the same
catalogue. The finite rational inequalities retain their explicit hypotheses.
Existence of cofinal witnesses and the energy estimates remain separate goals.
-/
set_option autoImplicit false
noncomputable section

namespace URHConditional.S01Core.Full.ConstructiveLink
variable {F : TheEndOfRH.RHFamilyData}

/-- The exact same registry can be tested using the URHFive Boolean checker.
The existence of witnesses at arbitrarily late scales remains a hypothesis. -/
theorem hard_iff_checked (A : ArithmeticInputs F) :
    HardRemainder A.data ↔
      ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧
        ∃ U : URHFive.SQMat m,
          URHFive.checkCertificate (C₀ A.data r) m U = true :=
  (partA_arithmetic_reduction A).symm.trans
    (URHFive.partA_iff_checked (C₀ A.data))

theorem hard_iff_canonical (A : ArithmeticInputs F) :
    HardRemainder A.data ↔
      ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧ 0 < m ∧
        URHFive.Strict (URHFive.certificate (C₀ A.data r) m
          (URHFive.witness (C₀ A.data r) m)) :=
  (partA_arithmetic_reduction A).symm.trans
    (URHFive.partA_iff_witness (C₀ A.data))

/-- Weighted finite Jensen, over the rationals. -/
theorem row_mix (s : Finset ℕ) (b x : ℕ → ℚ)
    (hb : ∀ i ∈ s, 0 ≤ b i) (hs : ∑ i ∈ s, b i ≤ 1) :
    (∑ i ∈ s, b i * x i) ^ 2 ≤ ∑ i ∈ s, b i * x i ^ 2 := by
  have hn : ∀ i ∈ s, 0 ≤ b i * x i ^ 2 :=
    fun i hi => mul_nonneg (hb i hi) (sq_nonneg _)
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => b i * x i) (f := b) (g := fun i => b i * x i ^ 2)
    hb hn (by
      intro i _
      exact le_of_eq (by ring))
  exact hc.trans (mul_le_of_le_one_left (Finset.sum_nonneg hn) hs)

/-- Tapered coefficient bound. In the application d is the fifth-power difference. -/
theorem prefix_cost_sq (s : Finset ℕ) (v d x : ℕ → ℚ)
    (hd : ∀ i ∈ s, 0 < d i) :
    (∑ i ∈ s, v i * |x i|) ^ 2 ≤
      (∑ i ∈ s, v i ^ 2 / d i) * ∑ i ∈ s, d i * x i ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun i => v i * |x i|) (f := fun i => v i ^ 2 / d i)
    (g := fun i => d i * x i ^ 2) ?_ ?_ ?_
  · exact fun i hi => div_nonneg (sq_nonneg _) (hd i hi).le
  · exact fun i hi => mul_nonneg (hd i hi).le (sq_nonneg _)
  · intro i hi
    have h := (hd i hi).ne'
    rw [mul_pow, sq_abs]
    apply le_of_eq
    field_simp <;> ring

/-- Only the 2-by-2 determinant and the first diagonal entry are needed. -/
theorem quadratic_nonneg {a b c : ℚ} (ha : 0 < a) (hd : b^2 ≤ a*c)
    (x y : ℚ) : 0 ≤ a*x^2 - 2*b*x*y + c*y^2 := by
  by_contra! hneg
  have h := mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg y)
  have hn := mul_neg_of_pos_of_neg ha hneg
  linarith only [hn, h, sq_nonneg (a*x-b*y)]

/-- The two endpoint potentials telescope when the next digit enters. -/
theorem potential_step {a u v A B x y : ℚ}
    (ha : 0 < a) (hu : v < u)
    (hd : ((u*A-v*B)/(a+1))^2 ≤
      (u-v)*((u*A^2-v*B^2)/(2*a+1))) :
    v*(x-B*y)^2/a - u*(x-A*y)^2/a ≤
      (u-v)*x^2 - ((u*A^2-v*B^2)/(2*a+1))*y^2 := by
  have hp := quadratic_nonneg (sub_pos.mpr hu) hd x y
  have h := mul_nonneg (show 0 ≤ (a+1)/a by positivity) hp
  have he :
      (u-v)*x^2 - ((u*A^2-v*B^2)/(2*a+1))*y^2 -
        (v*(x-B*y)^2/a - u*(x-A*y)^2/a) =
      (a+1)/a * ((u-v)*x^2 - 2*((u*A-v*B)/(a+1))*x*y +
        ((u*A^2-v*B^2)/(2*a+1))*y^2) := by
    have ha1 : 0 < a+1 := by positivity
    have ha2 : 0 < 2*a+1 := by positivity
    field_simp <;> ring
  apply sub_nonneg.mp
  rw [he]
  exact h

/-- For w_i = choose(a,i)*v^(a-i)*(u-v)^i, this proves the determinant
comparison after expanding the two powers. Both sums are finite. -/
theorem binomial_covariance (s : Finset ℕ) (w : ℕ → ℚ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i / ((i : ℚ)+1)) ^ 2 ≤
      ∑ i ∈ s, ∑ j ∈ s, w i * w j / ((i : ℚ)+(j : ℚ)+1) := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [div_mul_div_comm]
  apply div_le_div_of_nonneg_left (mul_nonneg (hw i hi) (hw j hj)) (by positivity)
  have hn : 0 ≤ (i : ℚ) * j := by positivity
  linarith only [hn]

/-- At the next endpoint the new coefficient cancels exactly. -/
theorem potential_cancel {b a x y c : ℚ} (h : b * a = 1) :
    x + c - b * (y + a*c) = x - b*y := by
  rw [mul_add, ← mul_assoc, h]
  ring

/-- Sum the local inequalities starting at coordinate n=2, indexed by i=0. -/
theorem telescope_contraction (f g V : ℕ → ℚ) (k : ℕ)
    (zero : V 0 = 0) (last : 0 ≤ V k)
    (step : ∀ i < k, V (i+1) - V i ≤ f i - g i) :
    ∑ i ∈ Finset.range k, g i ≤ ∑ i ∈ Finset.range k, f i := by
  have h : (∑ i ∈ Finset.range k, (V (i+1) - V i)) ≤
      ∑ i ∈ Finset.range k, (f i - g i) :=
    Finset.sum_le_sum (fun i hi => step i (Finset.mem_range.mp hi))
  rw [Finset.sum_range_sub V, zero, sub_zero, Finset.sum_sub_distrib] at h
  exact sub_nonneg.mp (last.trans h)

/-- Absorb the centered cubic and principal quadratic budgets. -/
theorem threshold {R L E Z : ℚ} (hL : 15 ≤ L)
    (e : E ≤ L^3) (z : Z ≤ L^2)
    (transfer : R^2 ≤ (4*L+3)*(2*E+2*Z)) : R ≤ 3*L^2 := by
  have h₁ := mul_le_mul_of_nonneg_left
    (show 2*E+2*Z ≤ 2*L^3+2*L^2 by linarith only [e,z])
    (show 0 ≤ 4*L+3 by linarith)
  have h₂ : 0 ≤ L^2 - 14*L - 6 := by
    nlinarith only [hL, sq_nonneg (L-15)]
  have h₃ := mul_nonneg (sq_nonneg L) h₂
  have h₄ : R^2 ≤ (3*L^2)^2 := by linarith only [transfer,h₁,h₃]
  by_contra! h
  have h₅ := mul_pos (sub_pos.mpr h) (show 0 < R + 3*L^2 by nlinarith)
  linarith only [h₄, h₅]

/-- Finite assembly after the row estimate and the two scalar budgets.
Here x is the pooled signed prefix and v is the nonnegative cost weight. -/
theorem finite_budget (s : Finset ℕ) (v d x : ℕ → ℚ) {L E Z : ℚ}
    (hv : ∀ i ∈ s, 0 ≤ v i) (hd : ∀ i ∈ s, 0 < d i)
    (hL : 15 ≤ L) (e : E ≤ L^3) (z : Z ≤ L^2)
    (hw : (∑ i ∈ s, v i^2 / d i) ≤ 4*L+3)
    (he : (∑ i ∈ s, d i * x i^2) ≤ 2*E+2*Z) :
    (∑ i ∈ s, v i * max 0 (-(x i))) ≤ 3*L^2 := by
  have hn : 0 ≤ ∑ i ∈ s, d i * x i^2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hd i hi).le (sq_nonneg _)
  have hc := (prefix_cost_sq s v d x hd).trans
    (mul_le_mul hw he hn (by linarith only [hL]))
  refine le_trans ?_ (threshold hL e z hc)
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hv i hi)
  exact max_le (abs_nonneg _) (neg_le_abs _)

end URHConditional.S01Core.Full.ConstructiveLink
end

#print axioms URHConditional.S01Core.Full.ConstructiveLink.hard_iff_checked
#print axioms URHConditional.S01Core.Full.ConstructiveLink.hard_iff_canonical
#print axioms URHConditional.S01Core.Full.ConstructiveLink.row_mix
#print axioms URHConditional.S01Core.Full.ConstructiveLink.prefix_cost_sq
#print axioms URHConditional.S01Core.Full.ConstructiveLink.quadratic_nonneg
#print axioms URHConditional.S01Core.Full.ConstructiveLink.potential_step
#print axioms URHConditional.S01Core.Full.ConstructiveLink.binomial_covariance
#print axioms URHConditional.S01Core.Full.ConstructiveLink.potential_cancel
#print axioms URHConditional.S01Core.Full.ConstructiveLink.telescope_contraction
#print axioms URHConditional.S01Core.Full.ConstructiveLink.threshold
#print axioms URHConditional.S01Core.Full.ConstructiveLink.finite_budget
