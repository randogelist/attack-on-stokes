import FRONTIER_PRIME.Expanded
import FRONTIER_PRIME.Euler.RealZetaBound

/-! On this real sequence both gamma arguments are positive integers.
A factorial estimate suffices, without complex asymptotics. -/

namespace FrontierPrime.Expanded
set_option autoImplicit false

private theorem dyadic_gamma {n k : ℕ} (hk : (k : ℝ) ≤ 8 * (2 : ℝ) ^ n) :
    ‖Complex.Gamma ((k : ℂ) + 1)‖ ≤
      Real.exp (24 * (((n : ℝ) + 1) * (2 : ℝ) ^ n)) := by
  rw [Complex.Gamma_nat_eq_factorial, Complex.norm_natCast]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hb : (k : ℝ) ≤ Real.exp ((n : ℝ) + 3) := by
    calc
      _ ≤ 8 * (2 : ℝ) ^ n := hk
      _ = (2 : ℝ) ^ (n + 3) := by rw [pow_add]; ring
      _ ≤ (Real.exp 1) ^ (n + 3) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = _ := by rw [← Real.exp_nat_mul, mul_one]; norm_num
  have hf : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  refine (hf.trans (pow_le_pow_left₀ (Nat.cast_nonneg k) hb k)).trans ?_
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  have hn : (n : ℝ) + 3 ≤ 3 * ((n : ℝ) + 1) := by
    linarith only [show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
  refine (mul_le_mul hk hn (by positivity) (by positivity)).trans_eq ?_
  ring

private theorem growth_mul {u v : ℂ} {a b : ℝ}
    (hu : ‖u‖ ≤ Real.exp a) (hv : ‖v‖ ≤ Real.exp b) :
    ‖u * v‖ ≤ Real.exp (a + b) := by
  rw [norm_mul, Real.exp_add]
  exact mul_le_mul hu hv (norm_nonneg _) (Real.exp_pos _).le

private theorem growth_pow {u : ℂ} {a : ℝ} (hu : ‖u‖ ≤ Real.exp a) (j : ℕ) :
    ‖u ^ j‖ ≤ Real.exp ((j : ℝ) * a) := by
  rw [norm_pow, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hu j

private theorem real_growth_aux (r c : ℕ) (a : ℂ) (Z : ℂ → ℂ)
    (hZ : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, 2 ≤ x → ‖Z (x : ℂ)‖ ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      let z := (((2 : ℝ) ^ (n + 2) + 2 : ℝ) : ℂ)
      ‖z * (z - 1) * Complex.exp (z * a) * Complex.Gamma (z / 2) ^ r *
        Complex.Gamma z ^ c * Z z‖ ≤ Real.exp (A * ((n : ℝ) + 1) * (2 : ℝ) ^ n) := by
  obtain ⟨C, hC, hZ⟩ := hZ
  have hC0 := zero_le_one.trans hC
  refine ⟨16 + 8 * ‖a‖ + 24 * (r : ℝ) + 24 * (c : ℝ) + C, by positivity, ?_⟩
  intro n
  let x : ℝ := (2 : ℝ) ^ (n + 2) + 2
  let z : ℂ := (x : ℂ)
  let B : ℝ := ((n : ℝ) + 1) * (2 : ℝ) ^ n
  have h2 : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hn : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hB : (2 : ℝ) ^ n ≤ B := le_mul_of_one_le_left (by positivity) hn
  have hx : 2 ≤ x := le_add_of_nonneg_left (by positivity)
  have hz : ‖z‖ = x := Complex.norm_of_nonneg (by linarith only [hx])
  have hx' : x + 1 ≤ 8 * (2 : ℝ) ^ n := by
    dsimp only [x]
    rw [pow_add]
    linarith only [h2]
  have hz' : ‖z‖ + 1 ≤ 8 * B := by rw [hz]; linarith only [hx', hB]
  have hzle : ‖z‖ ≤ 8 * B := by linarith only [hz']
  have hzsub : ‖z - 1‖ ≤ 8 * B := by
    refine (norm_sub_le z 1).trans ?_
    rwa [norm_one]
  have hlin : 8 * B ≤ Real.exp (8 * B) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have harch : ‖Complex.exp (z * a)‖ ≤ Real.exp (8 * B * ‖a‖) := by
    rw [Complex.norm_exp, Real.exp_le_exp]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hzle (norm_nonneg _)
  have hhalf : ‖Complex.Gamma (z / 2)‖ ≤ Real.exp (24 * B) := by
    have hh : z / 2 = ((2 ^ (n + 1) : ℕ) : ℂ) + 1 := by
      dsimp only [z, x]
      push_cast
      rw [pow_succ (2 : ℂ) (n + 1)]
      ring
    rw [hh]
    refine dyadic_gamma (n := n) ?_
    push_cast
    rw [pow_succ]
    linarith only [h2]
  have hfull : ‖Complex.Gamma z‖ ≤ Real.exp (24 * B) := by
    have hh : z = ((2 ^ (n + 2) + 1 : ℕ) : ℂ) + 1 := by
      dsimp only [z, x]
      push_cast
      ring
    rw [hh]
    refine dyadic_gamma (n := n) ?_
    push_cast
    rw [pow_add]
    linarith only [h2]
  have hlast : ‖Z z‖ ≤ Real.exp (C * B) := by
    refine (hZ x hx).trans ?_
    refine (le_mul_of_one_le_right hC0 (h2.trans hB)).trans ?_
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hpol := growth_mul (hzle.trans hlin) (hzsub.trans hlin)
  have h := growth_mul (growth_mul (growth_mul (growth_mul hpol harch)
    (growth_pow hhalf r)) (growth_pow hfull c)) hlast
  refine h.trans_eq ?_
  congr 1
  dsimp only [B]
  ring

theorem real_growth (K : Type) [Field K] [NumberField K] (r c : ℕ) (δ : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ,
      ‖completed r c δ (NumberField.dedekindZeta K)
        (((2 : ℝ) ^ (n + 2) + 2 : ℝ) : ℂ)‖ ≤
        Real.exp (A * ((n : ℝ) + 1) * (2 : ℝ) ^ n) := by
  let a := (δ : ℂ) / 2 - (r : ℂ) / 2 * (Real.log Real.pi : ℂ) -
    (c : ℂ) * (Real.log (2 * Real.pi) : ℂ)
  exact real_growth_aux r c a (NumberField.dedekindZeta K) (real_zeta_bound K)

end FrontierPrime.Expanded
