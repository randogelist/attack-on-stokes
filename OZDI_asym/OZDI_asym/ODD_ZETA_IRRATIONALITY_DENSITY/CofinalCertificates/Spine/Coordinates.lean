import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.CofinalCertificates.Spine.Divisor

/-! Rational values at the integer sites in §50.2. The two initial
coordinates have different bounds, and together save 3/32 in the sum. -/

set_option autoImplicit false

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

def b (N n : ℕ) : ℚ := (N : ℚ) / (n : ℚ) - (((N - 1) / n : ℕ) : ℚ)

/-- The mean fractional part at an integer site, using the last remainder. -/
def psi (n m : ℕ) : ℚ :=
  1/2 - ((m % n : ℕ) : ℚ) * ((n : ℚ) - ((m % n : ℕ) : ℚ)) /
    (2 * (m : ℚ) * (n : ℚ))

def coord (N i m : ℕ) : ℚ :=
  if i = 0 then 1 - 1 / (m : ℚ) - psi N m
  else muQ i * (psi i m - b N i * psi N m)

theorem b_bound {N n : ℕ} (hN : 0 < N) (hn : 0 < n) :
    0 < b N n ∧ b N n ≤ 1 := by
  have he : (N - 1) % n + n * ((N - 1) / n) + 1 = N := by
    rw [Nat.mod_add_div]
    omega
  have he' : (((N - 1) % n : ℕ) : ℚ) + (n : ℚ) * (((N - 1) / n : ℕ) : ℚ) + 1 =
      (N : ℚ) := by exact_mod_cast he
  have hpos : (0 : ℚ) < n := by exact_mod_cast hn
  have hr : (0 : ℚ) ≤ (((N - 1) % n : ℕ) : ℚ) := Nat.cast_nonneg _
  have hr' : (((N - 1) % n : ℕ) : ℚ) + 1 ≤ (n : ℚ) := by
    exact_mod_cast (show (N - 1) % n + 1 ≤ n from Nat.mod_lt _ hn)
  rw [mul_comm (n : ℚ)] at he'
  unfold b
  constructor
  · rw [sub_pos, lt_div_iff₀ hpos]
    linarith only [he', hr]
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos, add_mul, one_mul]
    linarith only [he', hr']

theorem b_one {N : ℕ} (hN : 0 < N) : b N 1 = 1 := by
  simp [b, Nat.cast_sub (show 1 ≤ N from hN)]

theorem psi_bound {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) :
    3/8 ≤ psi n m ∧ psi n m ≤ 1/2 := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hm' : (n : ℚ) ≤ m := by exact_mod_cast hm
  have hd : (0 : ℚ) < 2 * (m : ℚ) * (n : ℚ) :=
    mul_pos (mul_pos (by norm_num) (hn'.trans_le hm')) hn'
  let r : ℚ := ((m % n : ℕ) : ℚ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hr' : r < (n : ℚ) := Nat.cast_lt.mpr (Nat.mod_lt m hn)
  have h0 : 0 ≤ r * ((n : ℚ) - r) / (2 * (m : ℚ) * (n : ℚ)) :=
    div_nonneg (mul_nonneg hr (sub_nonneg.mpr hr'.le)) hd.le
  have h1 : r * ((n : ℚ) - r) / (2 * (m : ℚ) * (n : ℚ)) ≤ 1 / 8 := by
    rw [div_le_iff₀ hd]
    nlinarith only [sq_nonneg ((n : ℚ) - 2*r), mul_le_mul_of_nonneg_right hm' hn'.le]
  unfold psi
  dsimp only [r] at h0 h1
  constructor <;> linarith only [h0, h1]

private theorem sq_of_interval {x a : ℚ} (hl : -a ≤ x) (hu : x ≤ a) :
    x ^ 2 ≤ a ^ 2 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

private theorem mu_sq_of_interval (i : ℕ) {x a : ℚ} (hl : -a ≤ x) (hu : x ≤ a) :
    (muQ i * x) ^ 2 ≤ a ^ 2 := by
  rw [mul_pow]
  exact (mul_le_of_le_one_left (sq_nonneg x) (muQ_sq_le i)).trans (sq_of_interval hl hu)

theorem coord_zero_sq {N m : ℕ} (hN : 8 ≤ N) (hm : N ≤ m) :
    coord N 0 m ^ 2 ≤ (5/8 : ℚ) ^ 2 := by
  obtain ⟨hl, hu⟩ := psi_bound (show 0 < N by omega) hm
  have h8 : (8 : ℚ) ≤ m := by exact_mod_cast hN.trans hm
  have hpos : (0 : ℚ) < m := lt_of_lt_of_le (by norm_num) h8
  have h0 : (0 : ℚ) ≤ 1 / (m : ℚ) := div_nonneg zero_le_one hpos.le
  have h1 : 1 / (m : ℚ) ≤ 1 / 8 := by
    rw [div_le_iff₀ hpos]
    linarith only [h8]
  rw [coord, if_pos rfl]
  apply sq_of_interval <;> linarith only [hl, hu, h0, h1]

theorem coord_one_sq {N m : ℕ} (hN : 8 ≤ N) (hm : N ≤ m) :
    coord N 1 m ^ 2 ≤ (1/8 : ℚ) ^ 2 := by
  have hp : 0 < N := by omega
  obtain ⟨hl, hu⟩ := psi_bound hp hm
  obtain ⟨hl', hu'⟩ := psi_bound (n := 1) (by decide) (show 1 ≤ m by omega)
  rw [coord, if_neg (by decide : (1 : ℕ) ≠ 0), b_one hp, one_mul]
  apply mu_sq_of_interval <;> linarith only [hl, hu, hl', hu']

theorem coord_pos_sq {N i m : ℕ} (hi : 0 < i) (hiN : i ≤ N) (hm : N ≤ m) :
    coord N i m ^ 2 ≤ (1/2 : ℚ) ^ 2 := by
  have hp := hi.trans_le hiN
  obtain ⟨hl, hu⟩ := psi_bound hp hm
  obtain ⟨hl', hu'⟩ := psi_bound hi (hiN.trans hm)
  obtain ⟨hb, hb'⟩ := b_bound hp hi
  have h0 : 0 ≤ psi N m := by linarith only [hl]
  have ht := mul_nonneg hb.le h0
  have hs := (mul_le_of_le_one_left h0 hb').trans hu
  rw [coord, if_neg hi.ne']
  apply mu_sq_of_interval <;> linarith only [hl', hu', ht, hs]

theorem coord_sq_sum_sharp {N m : ℕ} (hN : 8 ≤ N) (hm : N ≤ m) :
    (∑ i ∈ Finset.range N, coord N i m ^ 2) ≤ (N : ℚ) / 4 - 3/32 := by
  have h2 : 2 ≤ N := by omega
  have hpair : (∑ i ∈ Finset.range 2, coord N i m ^ 2) =
      coord N 0 m ^ 2 + coord N 1 m ^ 2 := by
    simpa only [Finset.sum_range_one] using
      Finset.sum_range_succ (fun i => coord N i m ^ 2) 1
  have hsum := Finset.sum_range_add (fun i => coord N i m ^ 2) 2 (N - 2)
  rw [Nat.add_sub_of_le h2, hpair] at hsum
  have htail : (∑ i ∈ Finset.range (N - 2), coord N (2+i) m ^ 2) ≤
      ∑ _i ∈ Finset.range (N - 2), (1/2 : ℚ) ^ 2 := by
    refine Finset.sum_le_sum ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact coord_pos_sq (i := 2+i) (by omega) (by omega) hm
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_sub h2,
    Nat.cast_ofNat] at htail
  rw [hsum]
  linarith only [coord_zero_sq hN hm, coord_one_sq hN hm, htail]

theorem coord_sq_sum {N m : ℕ} (hN : 8 ≤ N) (hm : N ≤ m) :
    (∑ i ∈ Finset.range N, coord N i m ^ 2) ≤ (N : ℚ) / 4 := by
  linarith only [coord_sq_sum_sharp hN hm]

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal
