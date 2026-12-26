import RHRedPrimeRoot.RRProfile.BX26.Spine.Odd

/-! R05 (54). Exact integer J, including the case of an empty set of
positive exponents. Here we address cubic boundedness, not the limsup. -/
set_option autoImplicit false

namespace RHRedPrimeRoot.RRProfile.BX26

def J (j : ℕ) : ℕ := Nat.log 2 (V (2 * j^2) / V (j^2)^4)

theorem J_lt_iff (j k : ℕ) (hk : 0 < k) :
    J j < k ↔ V (2 * j^2) < 2^k * V (j^2)^4 := by
  have hd : 0 < V (j^2)^4 := pow_pos (V_pos _) _
  unfold J
  have he : V (2 * j^2) / V (j^2)^4 < 2^k ↔ V (2 * j^2) < 2^k * V (j^2)^4 := by
    have hh : 2^k ≤ V (2 * j^2) / V (j^2)^4 ↔ 2^k * V (j^2)^4 ≤ V (2 * j^2) :=
      Nat.le_div_iff_mul_le hd
    simpa only [not_le] using (not_congr hh)
  exact Iff.trans ⟨Nat.lt_pow_of_log_lt (by decide : 1 < (2:ℕ)),
    Nat.log_lt_of_lt_pow' hk.ne'⟩ he

theorem le_J_iff (j k : ℕ) (hk : 0 < k) :
    k ≤ J j ↔ 2^k * V (j^2)^4 ≤ V (2 * j^2) := by
  simpa only [not_lt] using (not_congr (J_lt_iff j k hk))

theorem J_cubic_iff (j K : ℕ) (hj : 0 < j) (hk : 0 < K) :
    J j < K * j^3 ↔ V (2 * j^2) < (2^K)^(j^3) * V (j^2)^4 := by
  rw [J_lt_iff j (K * j^3) (by positivity), pow_mul]

theorem J_four_iff :
    (∀ j : ℕ, 2 ≤ j → J j < 2 * j^3) ↔ IntegerTest 4 := by
  constructor
  · intro h j hj
    exact (J_cubic_iff j 2 (by omega) (by decide)).mp (h j hj)
  · intro h j hj
    exact (J_cubic_iff j 2 (by omega) (by decide)).mpr (h j hj)

def OddJ : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j → j % 2 = 1 → J j < K * j^3

theorem odd_J_iff : OddJ ↔ OddCubic := by
  constructor
  · rintro ⟨K, hk, N, h⟩
    refine ⟨Real.log ((2^K : ℕ) : ℝ), N, ?_⟩
    intro j hj ho
    have hu := (J_cubic_iff j K (by omega) hk).mp (h j hj ho)
    have hl := (log_test_iff (2^K) j (by positivity)).mp hu
    rw [mul_comm (Real.log ((2^K : ℕ) : ℝ))]
    exact hl.le
  · rintro ⟨D, N, h⟩
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨K, hk⟩ := exists_nat_gt (max (D / Real.log 2) 0)
    have hk0 : (0:ℝ) < K := (le_max_right _ _).trans_lt hk
    have hk' : 0 < K := by exact_mod_cast hk0
    have hD : D < Real.log ((2^K : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      exact (div_lt_iff₀ hp).mp ((le_max_left _ _).trans_lt hk)
    refine ⟨K, hk', N, ?_⟩
    intro j hj ho
    have hj0 : 0 < j := by omega
    apply (J_cubic_iff j K hj0 hk').mpr
    apply (log_test_iff (2^K) j (by positivity)).mpr
    rw [mul_comm ((j:ℝ)^3)]
    exact (h j hj ho).trans_lt (mul_lt_mul_of_pos_right hD (by positivity))

theorem rh_of_odd_J (h : OddJ) : _root_.RiemannHypothesis :=
  rh_of_odd_cubic (odd_J_iff.mp h)

end RHRedPrimeRoot.RRProfile.BX26
