import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Real.Basic

/-! Separation of bivariate monomials by total degree and second exponent. -/

noncomputable section

namespace Secondgen.Admission.FixedOdd

def deg2 (d : Fin 2 →₀ ℕ) : ℕ := d 0 + d 1

def weight (X r : ℝ) (d : Fin 2 →₀ ℕ) : ℝ := X ^ deg2 d * r ^ (d 1)

private theorem base_le_weight (X r : ℝ) (hX : 0 < X) (hr : 1 < r)
    (d : Fin 2 →₀ ℕ) : X ^ deg2 d ≤ weight X r d := by
  unfold weight
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (one_le_pow₀ (n := d 1) hr.le) (pow_pos hX (deg2 d)).le

theorem weight_ge (X r : ℝ) (hX : 1 ≤ X) (hr : 1 < r) (d : Fin 2 →₀ ℕ)
    (hd : 0 < deg2 d) : X ≤ weight X r d :=
  (le_self_pow₀ hX hd.ne').trans (base_le_weight X r (lt_of_lt_of_le zero_lt_one hX) hr d)

private theorem ordered_weights (X r : ℝ) (D : ℕ) (hX : 0 < X) (hr : 1 < r)
    (hD : r ^ D ≤ X) (d e : Fin 2 →₀ ℕ) (he : deg2 e ≤ D)
    (h : deg2 d < deg2 e ∨ (deg2 d = deg2 e ∧ d 1 < e 1)) :
    weight X r d * r ≤ weight X r e := by
  have hX1 : 1 ≤ X := (one_le_pow₀ hr.le).trans hD
  have hstep : weight X r d * r = X ^ deg2 d * r ^ (d 1 + 1) := by
    rw [weight, mul_assoc, pow_succ]
  rw [hstep]
  rcases h with hlt | ⟨heq, hlt⟩
  · have hsmall : d 1 + 1 ≤ D := by
      unfold deg2 at hlt he
      omega
    calc
      X ^ deg2 d * r ^ (d 1 + 1) ≤ X ^ deg2 d * X :=
        mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hr.le hsmall).trans hD)
          (pow_pos hX (deg2 d)).le
      _ = X ^ (deg2 d + 1) := (pow_succ X (deg2 d)).symm
      _ ≤ X ^ deg2 e := pow_le_pow_right₀ hX1 (Nat.succ_le_of_lt hlt)
      _ ≤ weight X r e := base_le_weight X r hX hr e
  · rw [weight, heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le (Nat.succ_le_of_lt hlt))
      (pow_pos hX (deg2 e)).le

theorem weights_separated (X r : ℝ) (D : ℕ) (hX : 0 < X) (hr : 1 < r)
    (hD : r ^ D ≤ X) (d e : Fin 2 →₀ ℕ) (hd : deg2 d ≤ D) (he : deg2 e ≤ D)
    (hne : d ≠ e) : weight X r d * r ≤ weight X r e ∨
      weight X r e * r ≤ weight X r d := by
  rcases lt_trichotomy (deg2 d) (deg2 e) with h | h | h
  · exact Or.inl (ordered_weights X r D hX hr hD d e he (Or.inl h))
  · rcases lt_trichotomy (d 1) (e 1) with h₁ | h₁ | h₁
    · exact Or.inl (ordered_weights X r D hX hr hD d e he (Or.inr ⟨h, h₁⟩))
    · exfalso
      apply hne
      apply Finsupp.ext
      intro i
      have cases₂ : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      rcases cases₂ i with rfl | rfl
      · unfold deg2 at h
        omega
      · exact h₁
    · exact Or.inr (ordered_weights X r D hX hr hD e d hd (Or.inr ⟨h.symm, h₁⟩))
  · exact Or.inr (ordered_weights X r D hX hr hD e d hd (Or.inl h))

end Secondgen.Admission.FixedOdd

end
