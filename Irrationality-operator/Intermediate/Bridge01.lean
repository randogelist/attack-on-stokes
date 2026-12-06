import Intermediate.Edge01
import Intermediate.Edge02

/-! B01 connects integer-form soundness to exact denominator clearing.
Its endpoints are conditional only on the explicit arithmetic/tail premises.
Native build evidence is recorded separately from this source. -/
namespace IrrationalityOperator.Intermediate

theorem B01_tail_admission_irrational (A B : ℕ → ℕ) (x : ℝ)
    (hB : ∀ n, 0 < B n)
    (ht : TailAdmission A B x) : Irrational x := by
  exact E01_integer_form_soundness x
    (E02_scaled_tail_to_integer_forms A B x hB ht)

theorem B01_exact_prefix_not_irrational (A B : ℕ → ℕ) (x : ℝ)
    (hB : ∀ n, 0 < B n)
    (hp : ExactPrefix A B x) : ¬ Irrational x := by
  exact E02_exact_prefix_rational A B x hB hp

end IrrationalityOperator.Intermediate
