import URHPivot.Spine.Mixed
import URHPivot.Spine.PairEstimate
import URHPivot.Spine.PairKernel
import URHPivot.Spine.PairSlope

/-! All two-coordinate restrictions of the original finite grids. -/
set_option autoImplicit false
namespace URHConditional.Pivot
open Registry TheEndOfRH LanglandsAssembly

def PairPositive (c : Code) : Prop :=
  ∀ m i j : ℕ, i < j → j < m → ∀ x y : ℚ, x ≠ 0 ∨ y ≠ 0 →
    0 < x * grid c m i i * x + x * grid c m i j * y +
      y * grid c m j i * x + y * grid c m j j * y

theorem row_pairs (e : Row) (hb : 60 ≤ e.bias) (pole : e.pole ≤ 1)
    (bound : ∀ a : ℕ, 2 ≤ a → |e.coeff a| ≤ (a:ℝ)) :
    PairPositive e.code := by
  intro m i j hij hj x y hn
  have hm : 2 ≤ m := by omega
  have size := PairError.digit_bound_one e m hm bound
  obtain ⟨hp, h₁, h₂⟩ := pair_slopes e.code m i j hij hb
    (PairError.weighted_sample e.code m i hm (lt_trans hij hj) pole size)
    (PairError.weighted_sample e.code m j hm hj pole size)
  exact pair_kernel_pos e.code m i j (by omega) hij hp h₁ h₂ x y hn

private theorem mangoldt_bound (a : ℕ) (ha : 2 ≤ a) :
    ArithmeticFunction.vonMangoldt a ≤ (a : ℝ) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  exact ArithmeticFunction.vonMangoldt_le_log.trans
    ((Real.log_le_sub_one_of_pos ha').trans (sub_le_self _ (by norm_num)))

theorem zeta_pairs : PairPositive zeta.code := by
  refine row_pairs zeta (by change 60 ≤ (60 : ℕ); decide)
    (by change (1 : ℕ) ≤ 1; decide) ?_
  intro a ha
  change |ArithmeticFunction.vonMangoldt a| ≤ (a : ℝ)
  rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mangoldt_bound a ha

theorem character_pairs (D : PrimitiveDirichletFactor) :
    PairPositive (dirichlet D).code := by
  letI : NeZero D.modulus := D.nonzero
  refine row_pairs (dirichlet D) ?_ ?_ ?_
  · change 60 ≤ 12 * (5 + ⌈Real.log (D.modulus : ℝ)⌉₊)
    omega
  · change (if D.modulus = 1 then 1 else 0 : ℕ) ≤ 1
    split <;> omega
  · intro a ha
    change |(D.character (a : ZMod D.modulus)).re * ArithmeticFunction.vonMangoldt a| ≤
      (a : ℝ)
    rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have h1 := (Complex.abs_re_le_norm (D.character (a : ZMod D.modulus))).trans
      (D.character.norm_le_one _)
    exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg h1).trans
      (mangoldt_bound a ha)

end URHConditional.Pivot

#print axioms URHConditional.Pivot.zeta_pairs
#print axioms URHConditional.Pivot.character_pairs
