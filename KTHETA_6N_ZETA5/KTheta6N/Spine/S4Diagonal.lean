import KTheta6N.Spine.S3FactorProduct
import KTheta6N.Spine.S3Shift

/-!
Candidate derivation of the diagonal factorial-product identity used by
STEP3. No local Lean execution or axiom audit has been performed.
-/

open Finset
open scoped BigOperators

namespace KTheta.SmallStep4.Diagonal

noncomputable section

/-- The previously constructed signed product agrees with its factorial
value on the diagonal. -/
theorem diagonal_factorial (a : ℕ) (ha : 1 ≤ a) :
    SmallStep3.FactorProduct.signedProduct a a =
      SmallStep3.FactorProduct.factorialValue a a := by
  have hset : (Icc 1 a).erase a = Icc 1 (a - 1) := by
    ext j
    simp only [mem_erase, mem_Icc]
    omega
  have hcard : (Icc 1 (a - 1)).card = a - 1 := by
    rw [Nat.card_Icc]
    omega
  have hneg :
      (∏ j ∈ Icc 1 (a - 1), ((j : ℚ)^2 - (a : ℚ)^2)) =
        (-1 : ℚ)^(a-1) *
          (∏ j ∈ Icc 1 (a - 1), (((a : ℚ) - j) * ((a : ℚ) + j))) := by
    calc
      _ = ∏ j ∈ Icc 1 (a - 1),
          ((-1 : ℚ) * (((a : ℚ) - j) * ((a : ℚ) + j))) := by
            apply Finset.prod_congr rfl
            intro j hj
            ring
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hsign : (-1 : ℚ)^a * (-1 : ℚ)^(a-1) = -1 := by
    rw [← pow_add]
    have he : a + (a-1) = 2*(a-1)+1 := by omega
    rw [he, pow_add, pow_mul]
    norm_num
  have hs := SmallStep3.Shifted.symmetric_product (a-1) a (by omega)
  have hchoose := Nat.choose_mul_factorial_mul_factorial
    (n := 2*a-1) (k := a-1) (by omega)
  have hsub : 2*a-1-(a-1) = a := by omega
  rw [hsub] at hchoose
  have hchooseQ :
      (((2*a-1).choose (a-1) : ℕ) : ℚ) *
        ((a-1).factorial : ℚ) * (a.factorial : ℚ) =
          ((2*a-1).factorial : ℚ) := by
    exact_mod_cast hchoose
  have hfact : ((a-1).factorial : ℚ) * (a : ℚ) = (a.factorial : ℚ) := by
    have ha' : a-1+1 = a := by omega
    have hn : (a-1).factorial * a = a.factorial := by
      simpa only [ha', Nat.mul_comm] using (Nat.factorial_succ (a-1)).symm
    exact_mod_cast hn
  have hfact2 : ((2*a).factorial : ℚ) =
      (2*(a : ℚ)) * ((2*a-1).factorial : ℚ) := by
    have ha' : 2*a-1+1 = 2*a := by omega
    have hn : (2*a).factorial = (2*a) * (2*a-1).factorial := by
      simpa only [ha'] using Nat.factorial_succ (2*a-1)
    exact_mod_cast hn
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hp :
      (∏ j ∈ Icc 1 (a - 1), (((a : ℚ) - j) * ((a : ℚ) + j))) =
        ((a-1).factorial : ℚ)^2 *
          (((2*a-1).choose (a-1) : ℕ) : ℚ) := by
    have hadd : a+(a-1) = 2*a-1 := by omega
    rw [hadd] at hs
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      Nat.choose_self, Nat.cast_one, mul_one] at hs
    convert hs using 1 <;> ring
  unfold SmallStep3.FactorProduct.signedProduct
    SmallStep3.FactorProduct.factorialValue
  rw [hset, hneg]
  have hsub0 : a-a = 0 := by omega
  rw [hsub0]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
  rw [hp]
  have hprod :
      (-1 : ℚ)^a *
          ((-1 : ℚ)^(a-1) *
            (((a-1).factorial : ℚ)^2 *
              (((2*a-1).choose (a-1) : ℕ) : ℚ))) *
          (-(2*(a : ℚ))) =
      2 * ((((2*a-1).choose (a-1) : ℕ) : ℚ) *
        ((a-1).factorial : ℚ) *
        (((a-1).factorial : ℚ) * (a : ℚ))) := by
    calc
      _ = ((-1 : ℚ)^a * (-1 : ℚ)^(a-1)) *
          (-2*(a : ℚ)) * ((a-1).factorial : ℚ)^2 *
          (((2*a-1).choose (a-1) : ℕ) : ℚ) := by ring
      _ = _ := by rw [hsign]; ring
  have hsum : a+a = 2*a := by omega
  rw [hsum, hprod, hfact, hchooseQ, hfact2]
  field_simp <;> ring

end
end KTheta.SmallStep4.Diagonal
