import CollatzPrefixCount.Spine.Progressions
import CollatzPrefixCount.Spine.Excess

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ConditionalClosure.Reciprocal20
open CollatzAP
open scoped Classical

/-- A later endpoint test pulls back to an earlier one on the same starts. -/
theorem excess_antitone {u t : ℕ} (hut : u ≤ t) (Z : ℕ) :
    excess t Z ≤ excess u Z := by
  let g := fun y => surplus t Z (orbit (t-u) y)
  have he : marked u g = marked t (surplus t Z) := by
    funext n
    unfold marked
    dsimp only [g]
    rw [← orbit_add, Nat.sub_add_cancel hut]
  have hc := excess_controls g u Z
  rw [he, excess_attained] at hc
  exact Nat.le_of_add_le_add_left hc

theorem excess_trivial (t Z : ℕ) : excess t Z ≤ 3 * Z := by
  have h := excess_attained t Z
  have hb := prefix_le (fun n => marked t (surplus t Z) n ∧ n % 3 = 2) Z
  omega

namespace Periods
open Finset

private theorem hits_count (t Z : ℕ) (g p : ℕ → Prop) :
    hits t g p Z = prefixCount (fun n => marked t g n ∧ p n) Z := by
  have count_bit (q : ℕ → Prop) :
      (∑ n ∈ Icc 1 Z, bit (q n)) = prefixCount q Z := by
    unfold bit prefixCount
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
  calc
    _ = ∑ n ∈ Icc 1 Z, bit (marked t g n ∧ p n) := by
      unfold hits
      refine Finset.sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
      · intro i hi
        have := mem_range.mp hi
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i _ k _ he
        omega
      · intro n hn
        obtain ⟨hl,hu⟩ := mem_Icc.mp hn
        exact ⟨n-1, mem_range.mpr (by omega), by omega⟩
      · intro i _
        by_cases hp : p (i+1) <;> by_cases hg : g (orbit t (i+1)) <;>
          simp [hp, hg, bit, marked]
    _ = _ := count_bit (fun n => marked t g n ∧ p n)

theorem endpoint_bound (t Z : ℕ) :
    Reciprocal20.excess t Z ≤ (Z / period t) * discrepancy t + 7 * period t := by
  let g := surplus t Z
  have h := hits_bound t Z g
  have ha : hits t g allStarts Z = prefixCount (marked t g) Z := by
    rw [hits_count]
    simp only [allStarts, and_true]
  rw [ha, hits_count] at h
  change 3 * prefixCount (fun n => marked t (surplus t Z) n ∧ n % 3 = 2) Z ≤
    prefixCount (marked t (surplus t Z)) Z + (Z / period t) * discrepancy t +
      7 * period t at h
  rw [excess_attained] at h
  omega

/-- A single natural constant absorbs all row and rounding costs. -/
theorem poly_two (m : ℕ) : ∃ K : ℕ, ∀ u : ℕ, u ^ m ≤ K * 2 ^ u := by
  obtain ⟨K,hK⟩ := exists_nat_ge (expConstant m)
  refine ⟨K, fun u => ?_⟩
  have hh : Real.exp (1/2) ≤ 2 := by
    have hs : Real.exp (1/2) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add, add_halves]
    nlinarith only [hs, Real.exp_one_lt_three]
  have hu : Real.exp ((u : ℝ) / 2) ≤ (2 : ℝ)^u := by
    rw [show (u : ℝ) / 2 = (u : ℝ) * (1/2) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hh u
  have hr : (u : ℝ)^m ≤ (K : ℝ) * 2^u :=
    (poly_exp m (Nat.cast_nonneg u)).trans
      (mul_le_mul hK hu (Real.exp_pos _).le (Nat.cast_nonneg K))
  exact_mod_cast hr

theorem dyadic_bound {m L K u Z : ℕ} (hh : u^m * discrepancy u ≤ L * 2^u)
    (hp : u^m ≤ K * 2^u) (hz : 4^u ≤ Z) :
    u^m * Reciprocal20.excess u Z ≤ (L + 21*K) * Z := by
  let k := Z / period u
  have hq : k * 2^u ≤ Z := by
    have h : period u * k ≤ Z := Nat.mul_div_le Z (period u)
    rw [period, mul_assoc, mul_comm (2^u)] at h
    omega
  have h₁ : u^m * (k * discrepancy u) ≤ L * Z := by
    calc
      _ = k * (u^m * discrepancy u) := by ring
      _ ≤ k * (L * 2^u) := Nat.mul_le_mul_left _ hh
      _ = L * (k * 2^u) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hq
  have h₂ : u^m * (7 * period u) ≤ 21*K * Z := by
    calc
      _ ≤ (K * 2^u) * (7 * period u) := Nat.mul_le_mul_right _ hp
      _ = 21*K * (4^u) := by
        unfold period
        rw [show (4:ℕ) = 2 * 2 by norm_num, mul_pow]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ hz
  refine (Nat.mul_le_mul_left _ (endpoint_bound u Z)).trans ?_
  rw [Nat.mul_add, Nat.add_mul]
  exact Nat.add_le_add h₁ h₂

/-- No interpolation in the word length is needed. The endpoint excess
can only decrease under composition with more steps of the same map. -/
theorem integer_of_histogram {m : ℕ} (h : DyadicHistogram m) : IntegerMix m := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨K,hK⟩ := poly_two m
  refine ⟨2^m * (L + 21*K) + 3, ?_⟩
  intro t Z hz _
  by_cases ht : t = 0
  · subst t
    rw [zero_add, one_pow, one_mul, Nat.add_mul]
    exact (excess_trivial 0 Z).trans (Nat.le_add_left _ _)
  let j := Nat.log 2 t
  let u : ℕ := 2 ^ j
  have hu : u ≤ t := Nat.pow_log_le_self _ ht
  have hv : t+1 ≤ 2 * u := by
    have hn := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t
    rw [pow_succ, Nat.mul_comm (2 ^ Nat.log 2 t) 2] at hn
    exact hn
  have hb := dyadic_bound (hL j) (hK u)
    ((pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 4) hu).trans hz)
  calc
    _ ≤ (2*u)^m * Reciprocal20.excess u Z :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hv m) (excess_antitone hu Z)
    _ = 2^m * (u^m * Reciprocal20.excess u Z) := by rw [mul_pow, mul_assoc]
    _ ≤ 2^m * ((L + 21*K) * Z) := Nat.mul_le_mul_left _ hb
    _ ≤ _ := by
      rw [← Nat.mul_assoc, Nat.add_mul (2^m * (L + 21*K)) 3]
      exact Nat.le_add_right _ _

end Periods
end ConditionalClosure.Reciprocal20
end
