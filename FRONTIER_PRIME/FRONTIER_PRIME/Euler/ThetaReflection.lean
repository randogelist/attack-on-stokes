import FRONTIER_PRIME.Euler.DedekindMoments
import FRONTIER_PRIME.Euler.ReflectMoments
import FRONTIER_PRIME.Euler.SymmetricLaplace

/-! The precise real reflection identity left to prove for the measure
of ideal norms and archimedean factors. It is an open obligation. -/
namespace FrontierPrime.Expanded
open MeasureTheory
attribute [local instance] kFieldNumberField
set_option autoImplicit false

noncomputable def fieldMeasure (m n : ℕ) : Measure ℝ :=
  idealGammaMeasure (KField m n) (rCount m n) (cCount m n) (logDiscK m n)

def ThetaReflection (m n : ℕ) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ReflectMeasure (fieldMeasure m n) a

theorem reflected_real_completion {m n : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hr : ReflectMeasure (fieldMeasure m n) a) (x : ℝ) (hx : 2 ≤ x) :
    symLaplace ((fieldMeasure m n).restrict (Set.Ioi 0)) a x =
      completed (rCount m n) (cCount m n) (logDiscK m n)
        (NumberField.dedekindZeta (KField m n)) x := by
  obtain ⟨hi,he⟩ :=
    idealGamma_spec (KField m n) (rCount m n) (cCount m n) (logDiscK m n) x hx
  have hh := reflected_moment ha hx hi hr
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hx1 : (x : ℂ) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr (by linarith))
  unfold fieldMeasure
  rw [completed_real_eq, ← he, hh, Complex.ofReal_add, ← integral_complex_ofReal]
  simp only [symLaplace, Complex.ofReal_add, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
  rw [mul_add, mul_div_cancel₀ _ (mul_ne_zero hx0 hx1), add_comm]

end FrontierPrime.Expanded
