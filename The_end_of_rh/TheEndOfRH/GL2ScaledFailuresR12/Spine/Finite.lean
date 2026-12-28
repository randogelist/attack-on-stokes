import Mathlib

/-! Finite and order-theoretic steps from the two changes of Gaussian and
the ten-stage argument. No distribution of zeros or primes is postulated. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open scoped Classical

namespace Flat

/-- Distinct poles enter a finset once irrespective of multiplicity. -/
def cancel (S : Finset ℂ) (d : ℕ) (center w : ℂ) : ℂ :=
  ∏ z ∈ S, (1 - ((w - center) / (z - center)) ^ d)

theorem at_center (S : Finset ℂ) {d : ℕ} (hd : d ≠ 0) (center : ℂ) :
    cancel S d center center = 1 := by
  simp [cancel, zero_pow hd]

theorem at_pole {S : Finset ℂ} {z center : ℂ} (hz : z ∈ S)
    (hne : z ≠ center) (d : ℕ) : cancel S d center z = 0 := by
  unfold cancel
  rw [← Finset.mul_prod_erase S _ hz, div_self (sub_ne_zero.mpr hne),
    one_pow, sub_self, zero_mul]

/-- At d = 2, the entire factor remaining after removal of a simple pole. -/
theorem remove_quadratic {S : Finset ℂ} {z center : ℂ} (hz : z ∈ S)
    (hne : z ≠ center) (w : ℂ) :
    cancel S 2 center w =
      (w - z) * ((2 * center - z - w) / (z - center)^2) *
        cancel (S.erase z) 2 center w := by
  have hn : z - center ≠ 0 := sub_ne_zero.mpr hne
  unfold cancel
  rw [← Finset.mul_prod_erase S _ hz]
  congr 1
  field_simp
  <;> ring

/-- Exponent comparisons used in (258), (266), (270) and (284). -/
theorem margins :
    (3 / 2 : ℝ) * (25 / 100000000) + 1 / 10^13 < (853 / 10^9) / 2 ∧
    (3 / 2 : ℝ) * (3 / 100000000) + 1 / 10^13 < (1 / 10^7) / 2 ∧
    (2 : ℝ) * (3 / 100000000) < 1 / 10^7 ∧
    (1 / 10^8 : ℝ) + 2 * (1 / 10^8)^2 + 200 / 10^11 < 13 / 10^9 ∧
    (13 / 10^9 : ℝ) < 3 / 10^8 := by
  norm_num

end Flat

namespace Stages

/-- One step of (276) when the support grows and all weights are positive. -/
theorem grow {α : Type*} (s t : Finset α) (h : s ⊆ t) (f g : α → ℝ)
    (r : ℝ) (hstep : ∀ i ∈ s, r * f i ≤ g i) (hg : ∀ i ∈ t, 0 ≤ g i) :
    r * (∑ i ∈ s, f i) ≤ ∑ i ∈ t, g i := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum hstep).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun i hi _ => hg i hi))

theorem propagate {G : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ m, r * G m ≤ G (m+1)) (m d : ℕ) :
    r^d * G m ≤ G (m+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hr).trans (hstep (m+d))

/-- The factor 1.522 pays for overlapping propagated failures.
The ratio table is explicit input to the finite summation. -/
theorem ten (u a : Fin 10 → ℝ) (G : ℝ) (j : Fin 10)
    (hj : 0 ≤ u j) (hG : u j ≤ G)
    (hratio : ∀ i, u i ≤ u j * a i)
    (htable : (∑ i, a i) ≤ 761 / 500) :
    (∑ i, u i) ≤ G * (761 / 500) := by
  calc
    _ ≤ ∑ i, u j * a i := Finset.sum_le_sum (fun i _ => hratio i)
    _ = u j * ∑ i, a i := (Finset.mul_sum ..).symm
    _ ≤ u j * (761 / 500) := mul_le_mul_of_nonneg_left htable hj
    _ ≤ _ := mul_le_mul_of_nonneg_right hG (by norm_num)

/-- A rational upper bound on the constant in (277). -/
theorem ten_constant {r : ℝ}
    (hl : (9137465 : ℝ) / 10000000 ≤ r) (hu : r ≤ (9137466 : ℝ) / 10000000) :
    (349 / 10^9 : ℝ) * (1203 / 50) / 31 * (761 / 500) * (1-r) / (1-r^10)
      < 60 / 10^9 := by
  have hr : 0 ≤ r := le_trans (by norm_num) hl
  have hp := pow_le_pow_left₀ hr hu 10
  have hden : 0 < 1 - r^10 := by linarith only [hp]
  apply (div_lt_iff₀ hden).mpr
  linarith only [hp, hl]

end Stages

namespace Selection

/-- Given unbounded partial sums of positive step sizes, arbitrarily late
high dyadic centers have a small next increment, as used in §90. -/
theorem high_with_small_increment (a step : ℕ → ℝ) (cut top : ℝ)
    (hbounded : ∀ n, a n ≤ top)
    (hhigh : ∀ N, ∃ n ≥ N, cut < a n)
    (hpos : ∀ n, 0 ≤ step n)
    (hdiv : ∀ n, ∀ b : ℝ, ∃ k : ℕ, b < ∑ i ∈ Finset.range k, step (n+i)) :
    ∀ N, ∃ n ≥ N, cut < a n ∧ a (n+1) - a n ≤ step n := by
  intro N
  by_contra hn
  obtain ⟨n, hnN, hcut⟩ := hhigh N
  have hstep (m : ℕ) (hm : N ≤ m) (ha : cut < a m) : a m + step m < a (m+1) := by
    have hh : ¬ a (m+1) - a m ≤ step m := fun e => hn ⟨m, hm, ha, e⟩
    linarith only [lt_of_not_ge hh]
  have hsum (k : ℕ) :
      cut < a (n+k) ∧ a n + (∑ i ∈ Finset.range k, step (n+i)) ≤ a (n+k) := by
    induction k with
    | zero => simpa using hcut
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_succ]
      have h := hstep (n+k) (by omega) ih.1
      constructor
      · linarith only [h, ih.1, hpos (n+k)]
      · linarith only [h, ih.2]
  obtain ⟨k, hk⟩ := hdiv n (top - a n)
  linarith only [hk, (hsum k).2, hbounded (n+k)]

end Selection
end R07GL2.Scaled.R12
end
