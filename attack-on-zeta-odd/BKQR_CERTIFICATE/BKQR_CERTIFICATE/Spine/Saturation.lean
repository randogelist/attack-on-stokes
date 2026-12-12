import BKQR_CERTIFICATE.Spine.Rows
import BKQR_CERTIFICATE.Spine.Growth

/-! If theta is rational the grid eventually has a single occupied tick.
No theorem on zeros, prime distribution, Euler--Maclaurin, or the real
harmonic phase is needed for this implication about the integer row. -/

namespace BKQ.Certificate
noncomputable section

theorem factorial_grid (j : ℕ) (hj : 32 ≤ j) : grid j ≤ j.factorial := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
      calc
        grid (j + 1) = grid j * 2 := by
          unfold grid
          rw [← Nat.add_assoc, pow_succ]
        _ ≤ j.factorial * 2 := Nat.mul_le_mul_right _ ih
        _ ≤ j.factorial * (j + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = (j + 1).factorial := by rw [Nat.factorial_succ, Nat.mul_comm]

theorem selected {j p : ℕ} (hp : p ∈ window j) :
    1 < p ∧ p ≤ cap j ∧ j.factorial ∣ p - 1 ∧ j.factorial < p := by
  obtain ⟨him, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp him
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  have hn := Nat.factorial_pos j
  have h₁ : j.factorial ≤ m * j.factorial := by
    simpa only [one_mul] using Nat.mul_le_mul_right j.factorial hlo
  have h₂ := Nat.mul_le_mul_right j.factorial hhi
  unfold cap
  refine ⟨by omega, by omega, ?_, by omega⟩
  exact ⟨m, by rw [Nat.mul_comm j.factorial m]; omega⟩

theorem correction_zero (s : Order) (j p : ℕ) (hg : grid j < p) :
    correction s j p = 0 := by
  cases s with
  | five =>
      change 5 * grid j / (12 * p) = 0
      exact Nat.div_eq_of_lt (by omega)
  | seven =>
      change 7 * (p - 1) * grid j / (10 * p * p) = 0
      apply Nat.div_eq_of_lt
      have hb := Nat.mul_le_mul (Nat.sub_le p 1) hg.le
      have hp : 0 < p := by omega
      have hh : 0 < p * p := Nat.mul_pos hp hp
      nlinarith only [hb, hh]

theorem scaled_error (s : Order) (eta : EtaEnclosure s)
    (j p : ℕ) (hp : p ∈ window j) :
    let N := grid j * poly s p
    0 < (N : ℝ) * (theta s - lower s (depth s j)) ∧
        (N : ℝ) * (theta s - lower s (depth s j)) < 1 := by
  let L := depth s j
  let N := grid j * poly s p
  have hl := depth_spec s j
  have hL : 1 ≤ L := by
    have := hl.1
    unfold startDepth at this
    dsimp [L]
    omega
  obtain ⟨hpos, hu⟩ := eta L hL
  obtain ⟨hp1, hpx, _, _⟩ := selected hp
  have hN : 0 < N := by
    have hpp : 0 < p := by omega
    have hp' : 0 < p - 1 := by omega
    exact Nat.mul_pos (show 0 < grid j by unfold grid; positivity)
      (Nat.mul_pos (pow_pos hpp _) hp')
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpoly : poly s p ≤ cap j ^ degree s := by
    calc
      poly s p ≤ p ^ (degree s - 1) * p := Nat.mul_le_mul_left _ (Nat.sub_le p 1)
      _ = p ^ degree s := by
        rw [← pow_succ, show degree s - 1 + 1 = degree s by cases s <;> decide]
      _ ≤ cap j ^ degree s := Nat.pow_le_pow_left hpx _
  have hn : N ≤ workSize s j := Nat.mul_le_mul_left (grid j) hpoly
  have ha : N * widthNum s L < widthDen s L :=
    lt_of_le_of_lt (Nat.mul_le_mul_right (widthNum s L) hn) hl.2
  have hb : (N : ℝ) * (widthNum s L : ℝ) < (widthDen s L : ℝ) := by
    exact_mod_cast ha
  have hd : (0 : ℝ) < (widthDen s L : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) ha
  refine ⟨mul_pos hN' hpos, ?_⟩
  refine lt_trans (mul_lt_mul_of_pos_left hu hN') ?_
  rw [← mul_div_assoc, div_lt_iff₀ hd, one_mul]
  exact hb

theorem floor_at_rational (t u : ℝ) (N G : ℕ) (z : ℤ)
    (hex : (N : ℝ) * t = (G : ℝ) * (z : ℝ))
    (herr : 0 < (N : ℝ) * (t - u) ∧ (N : ℝ) * (t - u) < 1) :
    ⌊(N : ℝ) * u⌋ % (G : ℤ) = (-1 : ℤ) % (G : ℤ) := by
  have hf : ⌊(N : ℝ) * u⌋ = (G : ℤ) * z - 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith only [hex, herr.1, herr.2]
  rw [hf]
  have hm : (G : ℤ) * z - 1 ≡ -1 [ZMOD (G : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-z, by ring⟩
  exact hm

theorem common_tick (s : Order) (eta : EtaEnclosure s)
    (a : ℤ) (b : ℕ) (hr : (b : ℝ) * theta s = (a : ℝ))
    (j : ℕ) (hj : 32 ≤ j) (hb : b ∣ j.factorial) (p : ℕ) (hp : p ∈ window j) :
    tick s j p = (-1 : ℤ) % (grid j : ℤ) := by
  obtain ⟨_, _, hd, hlarge⟩ := selected hp
  have hpdiv : b ∣ poly s p := dvd_mul_of_dvd_right (hb.trans hd) _
  obtain ⟨k, hk⟩ := hpdiv
  have hc := correction_zero s j p (lt_of_le_of_lt (factorial_grid j hj) hlarge)
  have he : ((grid j * poly s p : ℕ) : ℝ) * theta s =
      (grid j : ℝ) * (((k : ℤ) * a : ℤ) : ℝ) := by
    rw [hk]
    push_cast
    rw [← hr]
    ring
  unfold tick
  rw [hc, Nat.cast_zero, add_zero]
  exact floor_at_rational _ _ _ _ _ he (scaled_error s eta j p hp)

theorem loss_zero (s : Order) (j : ℕ)
    (he : ∀ p ∈ window j, tick s j p = (-1 : ℤ) % (grid j : ℤ)) :
    loss s j = 0 := by
  unfold loss
  refine Finset.sum_eq_zero fun p hp => ?_
  refine Finset.sum_eq_zero fun q hq => ?_
  simp [gap, he p hp, he q hq]

theorem full_of_loss_zero (s : Order) (j : ℕ) (hz : loss s j = 0) :
    h s j = 2 ^ j := by
  have hle : (rowData s j).2 ≤ (rowData s j).1 := by
    simp only [rowData, hz, mul_zero, Nat.sub_zero]
    exact Nat.le_add_right _ _
  unfold h rounded
  exact if_pos hle

theorem rational_saturates (s : Order) (eta : EtaEnclosure s)
    (q : ℚ) (hq : theta s = (q : ℝ)) : Saturates (h s) := by
  have hb : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hr : (q.den : ℝ) * theta s = (q.num : ℝ) := by
    rw [hq, Rat.cast_def]
    field_simp <;> ring
  refine ⟨32 + q.den, ?_⟩
  intro j hj
  have hv : q.den ∣ j.factorial := Nat.dvd_factorial hb (by omega)
  exact full_of_loss_zero s j
    (loss_zero s j (common_tick s eta q.num q.den hr j (by omega) hv))

theorem irrational_of_not_saturates (s : Order) (eta : EtaEnclosure s)
    (hn : ¬ Saturates (h s)) : Irrational (theta s) := by
  by_contra hq
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hq
  exact hn (rational_saturates s eta q hq)

end
end BKQ.Certificate
