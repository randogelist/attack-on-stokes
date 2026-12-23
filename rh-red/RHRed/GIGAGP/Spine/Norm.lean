import RHRed.GIGAGP.Spine.SignedHeight
import RHRed.GIGAGP.Spine.LogResidual
import Mathlib.Algebra.BigOperators.Pi

/-!
Pass from a selected height to the denominator of a rational product of
conjugates. The finite list of automorphisms may contain repetitions.
-/ 

set_option autoImplicit false

namespace GPArithmetic
open Finset Real
noncomputable section

variable {S : Finset ℕ} {c : ℝ} {W : ℂ}

theorem selected_conjugate (h : HeightLe c (selectedSquare S W)) (σ : ℂ ≃+* ℂ) :
    HeightLe c (selectedSquare S (σ W)) := by
  obtain ⟨H, α, e, hH, hα, he, hM⟩ := h
  refine ⟨σ H, α, e, (map_ne_zero σ).mpr hH, fun τ => hα (σ.trans τ), ?_, hM⟩
  intro i
  have hx := he ⟨i.1, σ.trans i.2⟩
  change ‖i.2 (σ (H * (if i.1.val ∈ S then W ^ 2 else 1)))‖ ≤ exp (e i.1.val) at hx
  by_cases hi : i.1.val ∈ S
  · simpa only [selectedSquare, if_pos hi, map_mul, map_pow] using hx
  · simpa only [selectedSquare, if_neg hi, map_mul, map_one] using hx

theorem selected_product {I : Type*} (s : Finset I) (σ : I → ℂ ≃+* ℂ)
    (h : HeightLe c (selectedSquare S W)) :
    HeightLe ((s.card : ℝ) * c) (selectedSquare S (∏ j ∈ s, σ j W)) := by
  have hprod : HeightLe (∑ _j ∈ s, c) (∏ j ∈ s, selectedSquare S (σ j W)) :=
    HeightLe.prod (fun j _ => selected_conjugate h (σ j))
  have he : (∏ j ∈ s, selectedSquare S (σ j W)) =
      selectedSquare S (∏ j ∈ s, σ j W) := by
    funext i
    by_cases hi : i.1.val ∈ S <;> simp [Finset.prod_apply, selectedSquare, hi, Finset.prod_pow]
  rw [he, sum_const, nsmul_eq_mul] at hprod
  exact hprod

theorem nat_local_norm (i : PrimePadicIso) {m : ℕ} (hm : m ≠ 0) :
    ‖i.2 (m : ℂ)‖ = ((i.1.val : ℝ) ^ m.factorization i.1.val)⁻¹ := by
  have ht : (m : ℚ_[i.1.val]) ≠ 0 := by exact_mod_cast hm
  rw [map_natCast, ← map_natCast (algebraMap ℚ_[i.1.val] (PadicAlgCl i.1.val)) m]
  change ‖((m : ℚ_[i.1.val]) : PadicAlgCl i.1.val)‖ = _
  rw [PadicAlgCl.norm_extends, Padic.norm_eq_zpow_neg_valuation ht,
    Padic.valuation_natCast, zpow_neg, zpow_natCast, Nat.factorization_def m i.1.property]

variable {b : ℕ} {a : ℤ} {κ : ℕ →₀ ℕ}

/-- On deficient primes the numerator is a unit. -/
theorem reduced_local_norm (hb : b ≠ 0) (hcop : Nat.Coprime a.natAbs b)
    (hrel : W * (b : ℂ) = (a : ℂ)) (i : PrimePadicIso)
    (hi : i.1.val ∈ (b.factorization - κ).support) :
    ‖i.2 W‖ = exp ((b.factorization i.1.val : ℝ) * log (i.1.val : ℝ)) := by
  have hlt : κ i.1.val < b.factorization i.1.val := deficit_mem_iff.mp hi
  have hd : i.1.val ∣ b :=
    Nat.dvd_of_factorization_pos (ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hlt))
  have hna : ¬ i.1.val ∣ a.natAbs := by
    intro h
    have hg := Nat.dvd_gcd h hd
    rw [hcop.gcd_eq_one] at hg
    exact (not_le_of_gt i.1.property.one_lt) (Nat.le_of_dvd Nat.one_pos hg)
  have ha : a.natAbs ≠ 0 := by
    intro h
    apply hna
    rw [h]
    exact dvd_zero _
  have hu := nat_local_norm i ha
  rw [Nat.factorization_eq_zero_of_not_dvd hna, pow_zero, inv_one] at hu
  have hn : ‖i.2 (a : ℂ)‖ = 1 := by
    cases a with
    | ofNat n => simpa using hu
    | negSucc n =>
        rw [Int.cast_negSucc, map_neg, norm_neg]
        simpa [Int.natAbs_negSucc] using hu
  have hm : ‖i.2 (W * (b : ℂ))‖ = ‖i.2 (a : ℂ)‖ :=
    congrArg (fun z : ℂ => ‖i.2 z‖) hrel
  have hp : (0 : ℝ) < (i.1.val : ℝ) := by exact_mod_cast i.1.property.pos
  rw [map_mul, norm_mul, nat_local_norm i hb, hn, ← div_eq_mul_inv,
    div_eq_iff (pow_pos hp _).ne', one_mul] at hm
  rw [← Real.log_pow, Real.exp_log (pow_pos hp _)]
  exact hm

/-- Subtract exactly the local denominator mass from the height before using
the project product formula. -/
theorem denominator_sum_le (hb : b ≠ 0) (hcop : Nat.Coprime a.natAbs b)
    (hrel : W * (b : ℂ) = (a : ℂ))
    (h : HeightLe c (selectedSquare (b.factorization - κ).support W)) :
    2 * (∑ p ∈ (b.factorization - κ).support,
      (b.factorization p : ℝ) * log (p : ℝ)) ≤ c := by
  let v : ℕ → ℝ := fun p => (b.factorization p : ℝ) * log (p : ℝ)
  have hcancel (x : ℝ) :
      Real.exp x ^ 2 * Real.exp (-(2 * x)) = 1 := by
    rw [pow_two, ← Real.exp_add, show x + x = 2 * x by ring, Real.exp_neg]
    exact mul_inv_cancel₀ (Real.exp_ne_zero _)
  have hc : HeightLe (c + ∑ p ∈ (b.factorization - κ).support, -(2 * v p)) 1 := by
    refine pay_on_primes h (fun p => -(2 * v p)) (fun _ hp => prime_of_deficit_mem hp) ?_ ?_
    · intro i hi
      simp only [Pi.one_apply, selectedSquare, if_pos hi, map_one, norm_one, map_pow,
        norm_pow, reduced_local_norm hb hcop hrel i hi, v]
      simpa [v] using (le_of_eq (hcancel (v i.1.val)).symm)
    · intro i hi
      simp [selectedSquare, hi]
  have h0 := hc.nonneg
  rw [sum_neg_distrib, ← mul_sum] at h0
  exact sub_nonneg.mp (by simpa only [sub_eq_add_neg, v] using h0)

end
end GPArithmetic
