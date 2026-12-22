import New.Heights.Heights

/-!
Charge a signed amount on a finite set of primes using the eventual prime
prefixes in HeightLe. Only the complement requires a lower bound for Y.
-/

set_option autoImplicit false

namespace GPArithmetic
open Filter Finset Real
noncomputable section

variable {S : Finset ℕ} {Y Z : PrimePadicIso → ℂ} {c : ℝ}

/-- The allowance can have either sign. -/
theorem pay_on_primes (hY : HeightLe c Y) (a : ℕ → ℝ)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (hin : ∀ i : PrimePadicIso, i.1.val ∈ S →
      ‖i.2 (Z i)‖ ≤ ‖i.2 (Y i)‖ * exp (a i.1.val))
    (hout : ∀ i : PrimePadicIso, i.1.val ∉ S → ‖i.2 (Z i)‖ ≤ ‖i.2 (Y i)‖) :
    HeightLe (c + ∑ p ∈ S, a p) Z := by
  obtain ⟨H, α, e, hH, hα, he, hM⟩ := hY
  let d : ℕ → ℝ := fun p => if p ∈ S then a p else 0
  refine ⟨H, α, fun p => e p + d p, hH, hα, ?_, ?_⟩
  · intro i
    have h : ‖i.2 (Z i)‖ ≤ ‖i.2 (Y i)‖ * exp (d i.1.val) := by
      by_cases hi : i.1.val ∈ S
      · simpa only [d, if_pos hi] using hin i hi
      · simpa only [d, if_neg hi, exp_zero, mul_one] using hout i hi
    rw [exp_add, map_mul, norm_mul]
    refine (mul_le_mul_of_nonneg_left h (norm_nonneg (i.2 H))).trans ?_
    rw [← mul_assoc, ← norm_mul, ← map_mul]
    exact mul_le_mul_of_nonneg_right (he i) (exp_pos _).le
  · filter_upwards [hM, eventually_ge_atTop (S.sup id + 1)] with M hM' hlarge
    have hsub : S ⊆ (range M).filter Nat.Prime := by
      intro p hp
      have hle : p ≤ S.sup id := Finset.le_sup (f := id) hp
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hS p hp⟩
    have hd : (∑ p ∈ (range M).filter Nat.Prime, d p) = ∑ p ∈ S, a p := by
      calc
        _ = ∑ p ∈ S, d p := (sum_subset (f := d) hsub (fun p _ hp => if_neg hp)).symm
        _ = _ := sum_congr rfl fun p hp => if_pos hp
    rw [sum_add_distrib, hd, ← add_assoc]
    exact add_le_add hM' le_rfl

theorem scalar_inverse_height {P : ℂ} {R : ℝ} (hP : P ≠ 0)
    (harch : ∀ σ : ℂ ≃+* ℂ, ‖σ P‖ ≤ exp R) :
    HeightLe R (fun _ => P⁻¹) := by
  refine ⟨P, R, fun _ => 0, hP, harch, ?_, ?_⟩
  · intro i
    simp [hP]
  · exact Filter.Eventually.of_forall fun _ => by simp

def selectedSquare (S : Finset ℕ) (W : ℂ) (i : PrimePadicIso) : ℂ :=
  if i.1.val ∈ S then W ^ 2 else 1

/-- On S use integrality of P. Away from S use the lower bound P ≤ Y² in
local absolute value. No pointwise upper bound for Y is required. -/
theorem selected_height {W P : ℂ} {R : ℝ} (a : ℕ → ℝ)
    (hS : ∀ p ∈ S, Nat.Prime p) (hY : HeightLe c Y) (hP : P ≠ 0)
    (harch : ∀ σ : ℂ ≃+* ℂ, ‖σ P‖ ≤ exp R)
    (hint : ∀ i : PrimePadicIso, i.1.val ∈ S → ‖i.2 P‖ ≤ 1)
    (hfloor : ∀ i : PrimePadicIso, i.1.val ∉ S → ‖i.2 P‖ ≤ ‖i.2 (Y i)‖ ^ 2)
    (hrow : ∀ i : PrimePadicIso, i.1.val ∈ S →
      ‖i.2 W‖ ≤ ‖i.2 (Y i)‖ * exp (a i.1.val)) :
    HeightLe (2 * c + R + ∑ p ∈ S, 2 * a p) (selectedSquare S W) := by
  have hh : HeightLe (2 * c + R) (Y ^ 2 * (fun _ => P⁻¹)) := by
    simpa only [Nat.cast_ofNat] using (hY.pow 2).mul (scalar_inverse_height hP harch)
  refine pay_on_primes hh (fun p => 2 * a p) hS ?_ ?_
  · intro i hi
    have hp : 0 < ‖i.2 P‖ := norm_pos_iff.mpr ((map_ne_zero i.2).mpr hP)
    simp only [selectedSquare, if_pos hi, Pi.mul_apply, Pi.pow_apply, map_mul, map_inv₀,
      map_pow, norm_mul, norm_inv, norm_pow]
    have hi' : 1 ≤ ‖i.2 P‖⁻¹ := (one_le_inv₀ hp).mpr (hint i hi)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hrow i hi) 2
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (sq_nonneg _) hi') (exp_pos _).le)
  · intro i hi
    have hp : 0 < ‖i.2 P‖ := norm_pos_iff.mpr ((map_ne_zero i.2).mpr hP)
    simp only [selectedSquare, if_neg hi, Pi.mul_apply, Pi.pow_apply, map_mul, map_inv₀,
      map_pow, norm_mul, norm_inv, norm_pow, map_one, norm_one]
    rw [← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
    exact hfloor i hi

end
end GPArithmetic
