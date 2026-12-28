import SO3Transfer.Twist.Spine.Rigidity

/-! Concrete specializations which do not import the six exponentials module. -/
namespace SO3Transfer.Twist
set_option autoImplicit false

example : ¬ Exact 0 :=
  fun h => zero_impossible (exact_implies_realizable h)

example : Exact (1 / 2) :=
  corrected (1 / 2) (by norm_num)

example : Exact (-(1 / 2)) :=
  corrected (-(1 / 2)) (by norm_num)

example (P : CompactSystem) : (Hits P (1 / 3)).Finite := by
  have h : ¬ Allowed ((1 / 3 : ℚ) : ℂ) := by
    rw [allowed_iff_square]
    norm_num
  simpa using rational_finite (1 / 3) h P

end SO3Transfer.Twist
