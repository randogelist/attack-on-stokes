import CollatzDeltaOne.Positive.Spine.Orbit

/-!
The payoff after Fourier inversion.  A frequency is indexed by a residue
modulo 3^h and one of its 3^k lifts.  The three principal terms have been
removed from the tail, and the vanishing terms can be represented by zero.
Parseval is stated for the normalized transform of the payoff.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The data needed from the character expansion and the window estimates. -/
structure FourierInput (h k : ℕ) (M B : ℝ) (P : Fin (3^h) → ℝ) where
  coeff : Fin (3^h) → ℂ
  tail : Fin (3^h) → Fin (3^k) → ℂ
  expansion : (3:ℝ)^k * M =
    3 * ((∑ a, P a) / (3:ℝ)^h) + (∑ i, ∑ j, coeff i * tail i j).re
  parseval : (∑ i, ‖coeff i‖ ^ 2) = (∑ a, P a ^ 2) / (3:ℝ)^h
  tail_bound : ∀ i j, ‖tail i j‖ ≤ B

/-- A cap and a bound on the mean give the needed second moment. -/
theorem payoff_second_moment {h : ℕ} {P : Fin (3^h) → ℝ}
    (hn : ∀ a, 0 ≤ P a) (hc : ∀ a, P a ≤ 10^6)
    (hm : (∑ a, P a) / (3:ℝ)^h ≤ 1) :
    (∑ a, P a ^ 2) ≤ 10^6 * (3:ℝ)^h := by
  have hs : (∑ a, P a) ≤ (3:ℝ)^h := by
    simpa only [one_mul] using
      (div_le_iff₀ (by positivity : 0 < (3:ℝ)^h)).mp hm
  calc
    _ ≤ ∑ a, (10:ℝ)^6 * P a := by
      refine sum_le_sum fun a _ => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hc a) (hn a)
    _ = (10:ℝ)^6 * ∑ a, P a := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

/-- Cauchy–Schwarz is applied to the distinct coefficients before lifting. -/
theorem coeff_l1_sq (h : ℕ) (c : Fin (3^h) → ℂ) :
    (∑ i, ‖c i‖) ^ 2 ≤ (3:ℝ)^h * (∑ i, ‖c i‖ ^ 2) := by
  simpa only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] using
    sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (3^h)))
      (fun _ => (1:ℝ)) (fun i => ‖c i‖)

theorem coeff_l1 {h k : ℕ} {M B : ℝ} {P : Fin (3^h) → ℝ}
    (f : FourierInput h k M B P) (hsq : (∑ a, P a ^ 2) ≤ 10^6 * (3:ℝ)^h) :
    (∑ i, ‖f.coeff i‖) ≤ Real.sqrt ((3:ℝ)^h) * 1000 := by
  have henergy : (∑ i, ‖f.coeff i‖ ^ 2) ≤ (10:ℝ)^6 := by
    rw [f.parseval]
    exact (div_le_iff₀ (by positivity : 0 < (3:ℝ)^h)).mpr hsq
  have hn : 0 ≤ ∑ i, ‖f.coeff i‖ := sum_nonneg fun _ _ => norm_nonneg _
  apply (sq_le_sq₀ hn (by positivity : 0 ≤ Real.sqrt ((3:ℝ)^h) * 1000)).mp
  calc
    _ ≤ (3:ℝ)^h * (∑ i, ‖f.coeff i‖ ^ 2) := coeff_l1_sq h f.coeff
    _ ≤ (3:ℝ)^h * (10:ℝ)^6 := mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (3:ℝ)^h)]
      norm_num

/-- Every coefficient occurs once per lift. -/
theorem lifted_tail_norm {h k : ℕ} {B : ℝ} (c : Fin (3^h) → ℂ)
    (t : Fin (3^h) → Fin (3^k) → ℂ) (ht : ∀ i j, ‖t i j‖ ≤ B) :
    ‖∑ i, ∑ j, c i * t i j‖ ≤ B * (3:ℝ)^k * (∑ i, ‖c i‖) := by
  calc
    _ ≤ ∑ i, ‖∑ j, c i * t i j‖ := norm_sum_le _ _
    _ ≤ ∑ i, B * (3:ℝ)^k * ‖c i‖ := by
      refine sum_le_sum fun i _ => ?_
      calc
        _ ≤ ∑ j, ‖c i * t i j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin (3^k), ‖c i‖ * B := by
          refine sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (ht i j) (norm_nonneg _)
        _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat]
          ring
    _ = _ := (mul_sum _ _ _).symm

/-- The absolute error of the weighted mean relative to its three main terms. -/
theorem weighted_error {h k : ℕ} {M B : ℝ} {P : Fin (3^h) → ℝ}
    (f : FourierInput h k M B P) (hsq : (∑ a, P a ^ 2) ≤ 10^6 * (3:ℝ)^h) :
    |(3:ℝ)^k * M - 3 * ((∑ a, P a) / (3:ℝ)^h)| ≤
      B * (3:ℝ)^k * Real.sqrt ((3:ℝ)^h) * 1000 := by
  let i₀ : Fin (3^h) := ⟨0, pow_pos (by decide : 0 < (3:ℕ)) h⟩
  let j₀ : Fin (3^k) := ⟨0, pow_pos (by decide : 0 < (3:ℕ)) k⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (f.tail_bound i₀ j₀)
  rw [f.expansion, add_sub_cancel_left]
  calc
    _ ≤ ‖∑ i, ∑ j, f.coeff i * f.tail i j‖ := Complex.abs_re_le_norm _
    _ ≤ B * (3:ℝ)^k * (∑ i, ‖f.coeff i‖) :=
      lifted_tail_norm f.coeff f.tail f.tail_bound
    _ ≤ B * (3:ℝ)^k * (Real.sqrt ((3:ℝ)^h) * 1000) :=
      mul_le_mul_of_nonneg_left (coeff_l1 f hsq) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

theorem weighted_payoff {h k : ℕ} {M B : ℝ} {P : Fin (3^h) → ℝ}
    (f : FourierInput h k M B P)
    (hmean : 1/16 < (∑ a, P a) / (3:ℝ)^h)
    (hsq : (∑ a, P a ^ 2) ≤ 10^6 * (3:ℝ)^h)
    (hB : B * (3:ℝ)^k * Real.sqrt ((3:ℝ)^h) * 1000 < 1/16) :
    1/8 < (3:ℝ)^k * M := by
  have he := (abs_lt.mp ((weighted_error f hsq).trans_lt hB)).1
  linarith only [he, hmean]

end CollatzDeltaOne.Positive.Windows
end
