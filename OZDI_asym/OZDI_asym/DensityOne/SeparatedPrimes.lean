import OZDI_asym.DensityOne.JetForm
import OZDI_asym.DensityOne.SmallPrimes

/-!
# Separated logarithmic samples for the whole grid

The degree-six prime cutoff supplies at least the square of the number
of coordinates. The polynomial comparison works at t = 0 as well.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem fourth_prime_inequality {x : ℝ} (hx : 2 ≤ x) :
    (x - 1) ^ 4 * Real.log (x ^ 6) ≤
      x ^ 6 * Real.log 2 - Real.log (x ^ 6 + 1) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx6 : 2 ≤ x ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 6
    linarith only [h]
  have hplus : Real.log (x ^ 6 + 1) ≤ 2 * Real.log (x ^ 6) := by
    have h : x ^ 6 + 1 ≤ (x ^ 6) ^ 2 := by
      nlinarith only [hx6, sq_nonneg (x ^ 6 - 1)]
    have hl := Real.log_le_log (by positivity) h
    rw [Real.log_pow (x ^ 6) 2, Nat.cast_ofNat] at hl
    exact hl
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith only [h]
  apply le_sub_iff_add_le.mpr
  calc
    _ ≤ ((x - 1) ^ 4 + 2) * Real.log (x ^ 6) := by
      rw [add_mul]
      exact add_le_add le_rfl hplus
    _ = ((x - 1) ^ 4 + 2) * (6 * Real.log x) := by
      rw [Real.log_pow, Nat.cast_ofNat]
    _ ≤ ((x - 1) ^ 4 + 2) * (6 * (x - 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx0) (by norm_num))
        (by positivity)
    _ ≤ x ^ 6 * (1 / 2) := by
      apply sub_nonneg.mp
      have hu := sub_nonneg.mpr hx
      rw [show x ^ 6 * (1 / 2) - ((x - 1) ^ 4 + 2) * (6 * (x - 1)) =
        ((x - 2) ^ 6 + 40 * (x - 2) ^ 3 + 120 * (x - 2) ^ 2 +
          108 * (x - 2) + 28) / 2 by ring]
      positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left htwo (by positivity)

/-- The same cutoff as in smallPrimeCount works for the square of the grid size. -/
theorem square_grid_prime_count (t : ℕ) :
    (t + 1) ^ 4 ≤ Nat.primeCounting ((t + 2) ^ 6) := by
  have hx : (2 : ℝ) ≤ (t : ℝ) + 2 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx6 : (1 : ℝ) < ((t : ℝ) + 2) ^ 6 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 6
    linarith only [h]
  suffices h : (((t + 1) ^ 4 : ℕ) : ℝ) ≤ (Nat.primeCounting ((t + 2) ^ 6) : ℝ) by
    exact Nat.cast_le.mp h
  refine le_trans ?_ (Chebyshev.pi_ge ((t + 2) ^ 6))
  simp only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [le_div_iff₀ (Real.log_pos hx6)]
  have h := fourth_prime_inequality hx
  rw [show (t : ℝ) + 2 - 1 = (t : ℝ) + 1 by ring] at h
  exact h

private theorem log_nat_spacing {n m s : ℕ} (hn : 0 < n) (hm : 0 < m) (hms : m ≤ s)
    (hlt : Real.log (n : ℝ) < Real.log (m : ℝ)) :
    1 / (s : ℝ) ≤ Real.log (m : ℝ) - Real.log (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hnm : n < m := lt_of_not_ge fun h =>
    (not_le_of_gt hlt) (Real.log_le_log hm' (Nat.cast_le.mpr h))
  have h : Real.log ((n : ℝ) / m) ≤ (n : ℝ) / m - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hn' hm')
  rw [Real.log_div hn'.ne' hm'.ne'] at h
  calc
    _ ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm' (Nat.cast_le.mpr hms)
    _ ≤ 1 - (n : ℝ) / m := by
      rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hm', one_mul, add_comm]
      exact_mod_cast (show n + 1 ≤ m from hnm)
    _ ≤ _ := by linarith only [h]

theorem separated_prime_samples (t : ℕ) {s : ℕ} (h : ((t + 2) ^ 6) ^ (t + 1) ≤ s) :
    ∃ Z : Finset ℝ, (grid t).card ^ 2 ≤ Z.card ∧ apart Z (1 / (s : ℝ)) ∧
      ∀ x ∈ Z, x ∈ Set.Icc (0 : ℝ) s ∧
        ∃ p : Nat.Primes, p.val ≤ (t + 2) ^ 6 ∧ x = Real.log p.val := by
  classical
  let P := Nat.primesLE ((t + 2) ^ 6)
  let f (n : ℕ) := Real.log (n : ℝ)
  have hq : (t + 2) ^ 6 ≤ s := by
    have h1 : 1 ≤ (t + 2) ^ 6 := one_le_pow₀ (by omega)
    refine le_trans ?_ h
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ t + 1 by omega)
  have hp (n : ℕ) (hn : n ∈ P) : 0 < n := (Nat.prime_of_mem_primesLE hn).pos
  have hs (n : ℕ) (hn : n ∈ P) : n ≤ s := (Nat.le_of_mem_primesLE hn).trans hq
  have hinj : Set.InjOn f (↑P : Set ℕ) := by
    intro n hn m hm he
    apply (Nat.cast_injective : Function.Injective (fun k : ℕ => (k : ℝ)))
    exact Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (hp n hn)))
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (hp m hm))) he
  refine ⟨P.image f, ?_, ?_, ?_⟩
  · have hg : (grid t).card ^ 2 = (t + 1) ^ 4 := by
      rw [grid, Finset.card_product, Finset.card_range]
      ring
    rw [hg, Finset.card_image_of_injOn hinj]
    unfold P
    rw [Nat.primesLE_card_eq_primeCounting]
    exact square_grid_prime_count t
  · intro x hx y hy hxy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    exact log_nat_spacing (hp n hn) (hp m hm) (hs m hm) hxy
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨⟨Real.log_nonneg (Nat.one_le_cast.mpr (hp n hn)),
      (Real.log_le_self (Nat.cast_nonneg n)).trans (Nat.cast_le.mpr (hs n hn))⟩,
      ⟨n, Nat.prime_of_mem_primesLE hn⟩, Nat.le_of_mem_primesLE hn, rfl⟩

end Secondgen.Admission.OZDIAsym.DensityOne

end
