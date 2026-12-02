
import Spine.Bridges.CriticalConvolution
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

namespace AttackOnStokes.Bridges.LatticeProduct

open MeasureTheory CriticalConvolution
noncomputable section

abbrev Frequency (n : ℕ) := Fin n → ℤ
abbrev Polynomial (n : ℕ) := AddMonoidAlgebra ℂ (Frequency n)

def character {n : ℕ} (x : Fin n → ℝ) : Multiplicative (Frequency n) →* ℂ where
  toFun k := Complex.exp (2*(Real.pi:ℂ)*Complex.I*∑ i, ((k.toAdd i : ℤ):ℂ)*(x i:ℂ))
  map_one' := by simp
  map_mul' k l := by
    change Complex.exp (2*(Real.pi:ℂ)*Complex.I*∑ i, (((k.toAdd i + l.toAdd i : ℤ):ℂ)*(x i:ℂ))) = _
    simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,mul_add,Complex.exp_add]

/-- Evaluation is the finite Fourier series on the unit torus with its
usual character exp(2π i k⋅x), for any representative x in real coordinates. -/
def evaluate {n : ℕ} (x : Fin n → ℝ) := AddMonoidAlgebra.lift ℂ ℂ (Frequency n) (character x)

theorem evaluate_series {n : ℕ} (x : Fin n → ℝ) (f : Polynomial n) :
    evaluate x f = ∑ k ∈ f.coeff.support, f.coeff k * Complex.exp (2*(Real.pi:ℂ)*Complex.I*∑ i, ((k i:ℤ):ℂ)*(x i:ℂ)) := by
  rw [evaluate,AddMonoidAlgebra.lift_apply']; rfl

/-- The counting-measure convolution is exactly the coefficient of the
pointwise product of two finite Fourier series on the torus. -/
theorem polynomial_product {n : ℕ} (f g : Polynomial n) :
    (∀ x, evaluate x (f*g) = evaluate x f * evaluate x g) ∧
      ∀ k, (f*g).coeff k = coefficient Measure.count f.coeff g.coeff k := by
  refine ⟨fun x => map_mul _ _ _,?_⟩
  intro k
  classical
  let h (z : Frequency n) := f.coeff z * g.coeff (k-z)
  have hi : Integrable h Measure.count := integrable_count_iff.mpr (summable_of_ne_finset_zero
    (s:=f.coeff.support) (fun z hz => by simp [h,Finsupp.notMem_support_iff.mp hz]))
  rw [AddMonoidAlgebra.coeff_mul_apply_left,coefficient]
  change _ = ∫ z, h z ∂Measure.count
  rw [integral_countable hi]
  simp only [measureReal_def,Measure.count_singleton,ENNReal.toReal_one,one_smul]
  rw [tsum_eq_sum (s:=f.coeff.support) (fun z hz => by simp [h,Finsupp.notMem_support_iff.mp hz])]
  simp [Finsupp.sum,h,sub_eq_add_neg,add_comm]

#print axioms polynomial_product
end
end AttackOnStokes.Bridges.LatticeProduct
