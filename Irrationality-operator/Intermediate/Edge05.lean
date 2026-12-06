import Intermediate.LacunaryCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! E05: exact denominator envelope, without an external analytic premise. -/
namespace IrrationalityOperator.Intermediate

theorem E05_lacunary_denominator_envelope (b d c e : ℕ)
    (hb : 2 ≤ b) (hd : 3 ≤ d) (n : ℕ) :
    (denominator (lacunaryB b d c e) n : ℝ) ≤ lacunaryU b d c e n := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hbpos : 0 < (b : ℝ) := by linarith
  have hdne : (d : ℝ) - 1 ≠ 0 := by linarith
  induction n with
  | zero => simp [denominator, lacunaryU]
  | succ n ih =>
    have hbudget :
        ((d : ℝ)^(n+1) - 1) / ((d : ℝ)-1) =
          ((d : ℝ)^n - 1) / ((d : ℝ)-1) + (d : ℝ)^n := by
      rw [pow_succ]
      field_simp [hdne] <;> ring
    have hexp : Real.exp ((d : ℝ)^n * Real.log (b : ℝ)) =
        (b : ℝ)^(d^n) := by
      rw [← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log hbpos]
    have hU :
        lacunaryU b d c e (n+1) =
          lacunaryU b d c e n *
            (((e : ℝ)+(c : ℝ)) * (b : ℝ)^(d^n)) := by
      unfold lacunaryU
      rw [hbudget, add_mul, Real.exp_add, hexp, pow_succ]
      ring
    have hbase : 1 ≤ (b : ℝ) := by linarith
    have hpow : 1 ≤ (b : ℝ)^(d^n) := one_le_pow₀ hbase
    have hc : 0 ≤ (c : ℝ) := by positivity
    have hB : (lacunaryB b d c e n : ℝ) ≤
        ((e : ℝ)+(c : ℝ)) * (b : ℝ)^(d^n) := by
      simp only [lacunaryB, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      nlinarith [mul_nonneg hc (sub_nonneg.mpr hpow)]
    have hUn : 0 ≤ lacunaryU b d c e n := by
      unfold lacunaryU
      positivity
    rw [denominator, Nat.cast_mul, hU]
    exact mul_le_mul ih hB (by positivity) hUn

end IrrationalityOperator.Intermediate
