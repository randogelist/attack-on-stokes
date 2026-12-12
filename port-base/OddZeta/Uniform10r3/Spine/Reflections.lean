import OddZeta.Uniform10r3.Spine.FiniteSolution

/-! Reflection identities for finite polynomial functionals. -/
noncomputable section
namespace UniformOddZeta

abbrev Poly := Polynomial ℝ
abbrev DualP := Poly →ₗ[ℝ] ℝ

def IsOddP (L : DualP) := ∀ P : Poly, L (P.comp (-Polynomial.X)) = - L P
def Tests (L : DualP) (A : Poly) :=
  ∀ H : Poly, L (A * H.comp ((Polynomial.X + Polynomial.C (1/2:ℝ))^2)) = 0
def KillsP (L : DualP) (P : Poly) := ∀ Q : Poly, L (P * Q) = 0
def FiniteP (L : DualP) := ∃ P : Poly, P ≠ 0 ∧ KillsP L P
def sqFactor (b : ℝ) : Poly := Polynomial.X ^ 2 - Polynomial.C (b ^ 2)
def seedA (r m : ℕ) : Poly :=
  Polynomial.X * (Polynomial.X + Polynomial.C ((m:ℝ)+1))^r *
    (Polynomial.X - Polynomial.C (m:ℝ))^(r+1)
def seedB (r m : ℕ) : Poly :=
  Polynomial.X * (Polynomial.X - Polynomial.C (m:ℝ))^r *
    (Polynomial.X + Polynomial.C ((m:ℝ)+1))^(r-1)

private theorem scalar_out (L : DualP) (A P : Poly) (a : ℝ) :
    L (A * (Polynomial.C a * P)) = a * L (A * P) := by
  rw [mul_left_comm A (Polynomial.C a), ← Polynomial.smul_eq_C_mul,
    map_smul, smul_eq_mul]

/-- Reflection about the origin after an arbitrary polynomial substitution. -/
private theorem flip_at (L : DualP) (A T : Poly)
    (h : ∀ i : ℕ, L (A * T ^ (2 * i)) = 0) (Q : Poly) :
    L (A * Q.comp (-T)) = -L (A * Q.comp T) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.add_comp, mul_add, mul_add,
      map_add, map_add, hp, hq]
    abel
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, scalar_out]
    by_cases hn : n % 2 = 0
    · have he : (-T) ^ n = T ^ n := by
        rw [show n = 2 * (n / 2) by omega, pow_mul, neg_sq, ← pow_mul]
      have hv : L (A * T ^ n) = 0 := by
        rw [show n = 2 * (n / 2) by omega]
        exact h _
      rw [he, hv, mul_zero, neg_zero]
    · have ho : (-T) ^ n = -(T ^ n) := by
        rw [show n = 2 * (n / 2) + 1 by omega, pow_succ, pow_mul, neg_sq,
          ← pow_mul, pow_succ T (2 * (n / 2))]
        ring
      rw [ho, mul_neg, map_neg, mul_neg]

theorem odd_of_even_zero (L : DualP) (h : ∀ i : ℕ, L (Polynomial.X ^ (2*i)) = 0) :
    IsOddP L := by
  intro P
  have he : ∀ i : ℕ, L (1 * Polynomial.X ^ (2 * i)) = 0 := by
    intro i
    rw [one_mul, h]
  simpa only [one_mul, Polynomial.comp_X] using flip_at L 1 Polynomial.X he P

/-- Pearson tests say that A times the functional is odd about -1/2. -/
theorem test_flip (L : DualP) (A : Poly) (h : Tests L A) (Q : Poly) :
    L (A * Q.comp (-Polynomial.X - 1)) = - L (A * Q) := by
  let c : Poly := Polynomial.C (1 / 2 : ℝ)
  let T : Poly := Polynomial.X + c
  let R : Poly := Polynomial.X - c
  have hc : c + c = 1 := by
    unfold c
    rw [← map_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, map_one]
  have he : ∀ i : ℕ, L (A * T ^ (2 * i)) = 0 := by
    intro i
    have hh := h (Polynomial.X ^ i)
    rw [Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul] at hh
    exact hh
  have hp : R.comp T = Polynomial.X := by
    unfold R T c
    rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
  have hm : R.comp (-T) = -Polynomial.X - 1 := by
    unfold R T
    rw [Polynomial.sub_comp, Polynomial.X_comp]
    have hcomp : c.comp (-(Polynomial.X + c)) = c := by
      unfold c
      rw [Polynomial.C_comp]
    rw [hcomp, ← hc]
    abel
  have hh := flip_at L A T he (Q.comp R)
  rw [Polynomial.comp_assoc, Polynomial.comp_assoc, hm, hp, Polynomial.comp_X] at hh
  exact hh

end UniformOddZeta
