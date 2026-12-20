import AttackOnTPC.RHTPC.Spine.Rank
import Mathlib.Data.Nat.GCD.BigOperators

/-! Consequences of the frozen inequality at ordinary cutoffs and at a twin start. -/
set_option autoImplicit false

open Filter

namespace AttackOnTPC.RHTPC

theorem S_nonneg (X : ℕ) : 0 ≤ S X :=
  Finset.sum_nonneg fun p _ => B_nonneg p

theorem twin_mem_survivors {X : ℕ} (hX : 3 ≤ X) (ht : TwinAt X) : X ∈ survivors X := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hX, le_rfl⟩, ht.1⟩, ?_⟩
  rw [primorialCut, Nat.coprime_prod_right_iff]
  intro q hq
  obtain ⟨hqI, _, hcube⟩ := Finset.mem_filter.mp hq
  have hq2 := (Finset.mem_Icc.mp hqI).1
  apply ht.2.coprime_iff_not_dvd.mpr
  intro hd
  have hle := Nat.le_of_dvd (show 0 < q by omega) hd
  have hlt : q < q^3 := by
    calc
      q < q^2 := by nlinarith
      _ ≤ q^3 := by
        rw [show q^3 = q^2*q by ring]
        exact Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem B_le_S_at_twin {X : ℕ} (hX : 3 ≤ X) (ht : TwinAt X) : B X ≤ S X :=
  Finset.single_le_sum (f := B) (fun p _ => B_nonneg p) (twin_mem_survivors hX ht)

/-- A bounded deficit makes the signed large-divisor remainder at most
    (1+ε)X. No lower bound on twin counts has been used. -/
theorem cx_remainder_upper (cx : CX_RH_TPC_MIXED_SIEVE)
    (hb : ∃ K : ℝ, ∀ X : ℕ, B X ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, R X ≤ (1+ε) * (X : ℝ) := by
  obtain ⟨K, hK⟩ := hb
  obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
  unfold CX_RH_TPC_MIXED_SIEVE at cx
  filter_upwards [cx, eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with X hx hn h1
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast h1
  have hx0 : (0 : ℝ) < X := lt_of_lt_of_le zero_lt_one hx1
  have hlarge : K < (X : ℝ) * ε :=
    (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hpow : (X : ℝ) ≤ (X : ℝ)^4 := by
    calc
      (X : ℝ) = (X : ℝ)^1 := by ring
      _ ≤ (X : ℝ)^4 := pow_le_pow_right₀ hx1 (by decide)
  have he4 := mul_le_mul_of_nonneg_right hpow he.le
  refine le_of_mul_le_mul_left ?_ (pow_pos hx0 3)
  linarith only [hx, S_nonneg X, hK X, hlarge, he4, B_nonneg X]

/-- At each sufficiently large twin start, the single last term of S
    absorbs the B/2 on the right of the conjecture. -/
theorem cx_twin_upper (cx : CX_RH_TPC_MIXED_SIEVE) :
    ∀ᶠ X : ℕ in atTop, TwinAt X →
      B X ≤ 2 * ((X : ℝ)^4 + (X : ℝ)^3 * |R X|) := by
  unfold CX_RH_TPC_MIXED_SIEVE at cx
  filter_upwards [cx, eventually_ge_atTop (3 : ℕ)] with X hx h3
  intro ht
  have hR := mul_le_mul_of_nonneg_left (neg_le_abs (R X))
    (show (0 : ℝ) ≤ (X : ℝ)^3 by positivity)
  linarith only [hR, hx, B_le_S_at_twin h3 ht]

end AttackOnTPC.RHTPC
