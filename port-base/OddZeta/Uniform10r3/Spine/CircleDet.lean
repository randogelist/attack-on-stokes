import OddZeta.Uniform10r3.Spine.Circles
import OddZeta.Uniform10r3.Spine.VandermondeLog
import OddZeta.Uniform10r3.Spine.Alternant

/-! A bound for the product of the two reciprocal alternants. Repeated
nodes need no logarithmic convention since the determinants then vanish. -/
noncomputable section
namespace UniformOddZeta.Fourier
open Real Alternant

def circleCost (K R N x : ℝ) :=
  -K^2 * log 4 + N^2 * T x + N * (K - C x * N) * b0 x +
    (K * log 4 + 10 * K^2 / R + 2 * K * log R)

theorem circle_vandermonde {k : ℕ} (m : Fin k → ℝ) (u : Fin k → ℂ) (R N x : ℝ)
    (hk : 1 ≤ k) (hR : 4 ≤ R)
    (hm : ∀ i, R + 1 ≤ m i) (hu : ∀ i, ‖u i‖ ≤ (R⁻¹)^3) :
    ‖(Matrix.vandermonde (fun i => reciprocal R (m i) (u i))).det‖ ^ 2 *
        exp (N * (∑ i, quartic x ((R / m i)^2))) ≤ exp (circleCost k R N x) := by
  let z := fun i => reciprocal R (m i) (u i)
  by_cases hn : (Matrix.vandermonde z).det = 0
  · change ‖(Matrix.vandermonde z).det‖ ^ 2 * _ ≤ _
    rw [hn, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact (exp_pos _).le
  have hi := Matrix.det_vandermonde_ne_zero_iff.mp hn
  have hb := circle_bound Finset.univ m u R N x (by simpa using hk) hR
    (fun i _ => hm i) (fun i _ => hu i)
    (fun i _ j hj => hi.ne (Finset.mem_erase.mp hj).1.symm)
  rw [← vandermonde_log z hi, Finset.card_univ, Fintype.card_fin] at hb
  have hh := Real.exp_le_exp.mpr hb
  rw [exp_add, two_mul, exp_add, exp_log (norm_pos_iff.mpr hn), ← sq] at hh
  exact hh

theorem circle_alternants {k : ℕ} (m : Fin k → ℝ) (u : Fin k → ℂ) (R N x : ℝ)
    (hk : 1 ≤ k) (hR : 4 ≤ R)
    (hm : ∀ i, R + 1 ≤ m i) (hu : ∀ i, ‖u i‖ ≤ (R⁻¹)^3)
    (b : ℕ) (e f : Fin k → ℕ) (he : ∀ i, e i < k+b) (hf : ∀ i, f i < k+b) :
    ‖(powers e (fun i => reciprocal R (m i) (u i))).det‖ *
      ‖(powers f (fun i => reciprocal R (m i) (u i))).det‖ *
        exp (N * (∑ i, quartic x ((R / m i)^2))) ≤
      (((2:ℝ)^k)^(b^2))^2 * exp (circleCost k R N x) := by
  let z := fun i => reciprocal R (m i) (u i)
  have hz : ∀ i, ‖z i‖ ≤ 1 := by
    intro i
    unfold z reciprocal
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (radial_node R (m i) (u i) hR (hm i) (hu i)).2
  have ht := mul_le_mul (alternant_bound e z b hz he) (alternant_bound f z b hz hf)
    (norm_nonneg _) (by positivity)
  rw [← sq, mul_pow] at ht
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (circle_vandermonde m u R N x hk hR hm hu) (by positivity)

end UniformOddZeta.Fourier
