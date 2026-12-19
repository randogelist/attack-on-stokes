import Mathlib.Algebra.Group.Int.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Phase rigidity for the fixed reflected pair. The pole exclusion is essential
because complex division is total in Lean. -/

noncomputable section

open Filter
open scoped Topology

namespace OZDI.FixedPair

def TangentLimit (σ : ℂ ≃+* ℂ) : Prop :=
  (∀ᶠ n : ℕ in atTop, Complex.cos ((n : ℂ) * σ (Real.pi : ℂ)) ≠ 0) ∧
    Tendsto (fun n : ℕ => Complex.tan ((n : ℂ) * σ (Real.pi : ℂ))) atTop (𝓝 0)

private theorem tangent_step {z a : ℂ}
    (hz : Complex.cos z ≠ 0) (hza : Complex.cos (z + a) ≠ 0) :
    (Complex.cos a - Complex.tan z * Complex.sin a) * Complex.tan (z + a) =
      Complex.tan z * Complex.cos a + Complex.sin a := by
  apply mul_right_cancel₀ hz
  calc
    _ = Complex.tan (z + a) *
        (Complex.cos z * Complex.cos a -
          (Complex.tan z * Complex.cos z) * Complex.sin a) := by ring
    _ = Complex.sin (z + a) := by
      rw [Complex.tan_mul_cos hz, ← Complex.cos_add, Complex.tan_mul_cos hza]
    _ = (Complex.tan z * Complex.cos a + Complex.sin a) * Complex.cos z := by
      rw [Complex.sin_add, ← Complex.tan_mul_cos hz]
      ring

/-- Two consecutive tangent readings determine the sine of the step. -/
theorem sin_zero_of_tangent_limit {a : ℂ}
    (hc : ∀ᶠ n : ℕ in atTop, Complex.cos ((n : ℂ) * a) ≠ 0)
    (ht : Tendsto (fun n : ℕ => Complex.tan ((n : ℂ) * a)) atTop (𝓝 0)) :
    Complex.sin a = 0 := by
  have hs : Tendsto (fun _ : ℕ => Complex.sin a) atTop (𝓝 (Complex.sin a)) :=
    tendsto_const_nhds
  have hb : Tendsto (fun _ : ℕ => Complex.cos a) atTop (𝓝 (Complex.cos a)) :=
    tendsto_const_nhds
  have ht' : Tendsto (fun n : ℕ => Complex.tan (((n + 1 : ℕ) : ℂ) * a))
      atTop (𝓝 0) := ht.comp (tendsto_add_atTop_nat 1)
  have he : (fun n : ℕ =>
      (Complex.cos a - Complex.tan ((n : ℂ) * a) * Complex.sin a) *
        Complex.tan (((n + 1 : ℕ) : ℂ) * a)) =ᶠ[atTop]
      (fun n : ℕ => Complex.tan ((n : ℂ) * a) * Complex.cos a + Complex.sin a) := by
    filter_upwards [hc, (tendsto_add_atTop_nat 1).eventually hc] with n hn hn'
    change Complex.cos (((n + 1 : ℕ) : ℂ) * a) ≠ 0 at hn'
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hn' ⊢
    exact tangent_step hn hn'
  have hl := ((hb.sub (ht.mul hs)).mul ht').congr' he
  have h := tendsto_nhds_unique ((ht.mul hb).add hs) hl
  simpa using h

theorem pi_multiple (σ : ℂ ≃+* ℂ) (h : TangentLimit σ) :
    ∃ k : ℤ, σ (Real.pi : ℂ) = (k : ℂ) * (Real.pi : ℂ) :=
  Complex.sin_eq_zero_iff.mp (sin_zero_of_tangent_limit h.1 h.2)

/-- The two integer multipliers for an automorphism and its inverse are units. -/
theorem theta_fixed (σ : ℂ ≃+* ℂ) (h : TangentLimit σ) (hi : TangentLimit σ.symm) :
    σ ((Real.pi : ℂ) ^ 2) = (Real.pi : ℂ) ^ 2 := by
  obtain ⟨i, hi'⟩ := pi_multiple σ h
  obtain ⟨j, hj⟩ := pi_multiple σ.symm hi
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hcomp := congrArg σ.symm hi'
  rw [σ.symm_apply_apply, map_mul, map_intCast, hj, ← mul_assoc] at hcomp
  have hm : (i : ℂ) * (j : ℂ) = 1 :=
    mul_right_cancel₀ hp (hcomp.symm.trans (one_mul _).symm)
  have hm' : i * j = 1 := by exact_mod_cast hm
  rw [map_pow, hi']
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hm' with hi1 | hi1 <;> simp [hi1]

end OZDI.FixedPair
