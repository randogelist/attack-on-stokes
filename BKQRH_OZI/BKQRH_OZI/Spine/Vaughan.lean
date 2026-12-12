import BKQRH_OZI.Spine.MangoldtInverse

/-!
Vaughan's identity in the Dirichlet convolution ring, and its image
under the normalized polynomial twist. All cutoff identities are exact.
They supply no cancellation estimate for the resulting sums.
-/

noncomputable section
namespace BKQ
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
set_option autoImplicit false

def arithCut (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ U then f n else 0, by simp⟩

theorem vaughan_split (A B : ArithmeticFunction ℝ) :
    Λ = A * ArithmeticFunction.log - A * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * B +
      B + ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - A) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (Λ - B) := by
  rw [← zeta_mul_vonMangoldt, sub_mul, coe_moebius_mul_coe_zeta]
  ring

def twistMap (Q : Polynomial ℝ) (X : ℕ) : ArithmeticFunction ℝ →+ ℂ where
  toFun f := (∑ n ∈ Finset.Icc 0 X, (f n : ℂ) * phaseChar 1 (Q.eval (n : ℝ))) / (X : ℂ)
  map_zero' := by simp
  map_add' f g := by
    simp only [ArithmeticFunction.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib,
      add_div]

theorem twisted_vaughan (Q : Polynomial ℝ) (X U V : ℕ) :
    let A := arithCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let B := arithCut V Λ
    twistedMangoldt Q X =
      twistMap Q X (A * ArithmeticFunction.log) -
      twistMap Q X (A * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * B) +
      twistMap Q X B +
      twistMap Q X (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - A) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (Λ - B)) := by
  intro A B
  have he := congrArg (twistMap Q X) (vaughan_split A B)
  rw [map_add, map_add, map_sub] at he
  exact he

end BKQ
end
