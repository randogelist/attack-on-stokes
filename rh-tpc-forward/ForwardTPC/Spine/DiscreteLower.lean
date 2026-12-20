import AttackOnTPC.RHTPC.Spine.SquareInjection

/-!
# A one-sided bound suffices for the twice-summed defect

Discard all proper prime powers. Absorb the finite initial segment into K,
then add 4K / sqrt j to each defect so its triangular sums start nonnegative.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

def UpperIntegratedPsi : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    integratedPsi n ≤ (n : ℝ)^2 / 2 + C * n * Real.sqrt n

theorem discrete_lower_of_upper (h : UpperIntegratedPsi) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      -(K * n * Real.sqrt n) ≤ discreteSignal n := by
  obtain ⟨C, hC, hu⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 hu
  let A := ∑ j ∈ Finset.range N, |discreteSignal j|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨2 + 4 * C + A, by positivity, ?_⟩
  intro n hn
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hlin := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) hs
  by_cases hlarge : N ≤ n
  · have hlow := discreteSignal_lower n 0 hn (by simp)
    rw [Nat.cast_zero, zero_mul, add_zero] at hlow
    have hu' := hN (n+1) (by omega)
    rw [Nat.cast_add, Nat.cast_one] at hu'
    have hshift : Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt n := by
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      linarith only [hx]
    have hmul := mul_le_mul (show (n : ℝ) + 1 ≤ 2 * n by linarith only [hx])
      hshift (Real.sqrt_nonneg _) (by positivity)
    have hterm := mul_le_mul_of_nonneg_left hmul hC.le
    have hpen := mul_nonneg hA (show 0 ≤ (n : ℝ) * Real.sqrt n by positivity)
    linarith only [hlow, hu', hterm, hlin, hpen, hx]
  · have hterm : |discreteSignal n| ≤ A :=
      Finset.single_le_sum (f := fun j => |discreteSignal j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (lt_of_not_ge hlarge))
    have hprod : 1 ≤ (n : ℝ) * Real.sqrt n := by linarith only [hx, hlin]
    have hcap := le_mul_of_one_le_right hA hprod
    have hrest : 0 ≤ (2 + 4 * C) * (n : ℝ) * Real.sqrt n := by positivity
    linarith only [hcap, hrest, hterm, neg_le_abs (discreteSignal n)]

def modifiedDefect (K : ℝ) (j : ℕ) : ℝ :=
  primeLogDefect j + 4 * K / Real.sqrt j

private theorem defect_sum_step (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Icc 2 (n+1), f j) = (∑ j ∈ Finset.Icc 2 n, f j) + f (n+1) := by
  have he : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [he, Finset.sum_insert (by simp), add_comm]

private theorem defect_base_sum {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Icc 2 n, ((n : ℝ) + 1 - (j : ℝ))) = (n : ℝ) * ((n : ℝ)-1) / 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have he : (∑ j ∈ Finset.Icc 2 n, (((n+1 : ℕ) : ℝ) + 1 - (j : ℝ))) =
        (∑ j ∈ Finset.Icc 2 n, ((n : ℝ) + 1 - (j : ℝ))) +
          ∑ _j ∈ Finset.Icc 2 n, (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [defect_sum_step _ hn, he, ih, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
      Nat.cast_sub (show 2 ≤ n+1 by omega)]
    push_cast
    ring

private theorem defect_correction_lower {n : ℕ} (hn : 2 ≤ n) {K : ℝ} (hK : 0 < K) :
    K * n * Real.sqrt n ≤
      ∑ j ∈ Finset.Icc 2 n, ((n : ℝ) + 1 - (j : ℝ)) * (4 * K / Real.sqrt j) := by
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) < n := by linarith only [hx]
  have hs := Real.sqrt_pos.mpr hx0
  calc
    _ ≤ (∑ j ∈ Finset.Icc 2 n, ((n : ℝ) + 1 - (j : ℝ))) * (4 * K / Real.sqrt n) := by
      rw [defect_base_sum hn, ← mul_div_assoc, le_div_iff₀ hs, mul_assoc (K * (n : ℝ)),
        Real.mul_self_sqrt hx0.le]
      have haux := mul_le_mul_of_nonneg_left hx (show 0 ≤ K * (n : ℝ) by positivity)
      linarith only [haux]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      obtain ⟨hj2, hjn⟩ := Finset.mem_Icc.mp hj
      have hj0 : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hle : (j : ℝ) ≤ n := Nat.cast_le.mpr hjn
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hj0)
          (Real.sqrt_le_sqrt hle)) (by linarith only [hle])

theorem modified_nonneg_of_upper (h : UpperIntegratedPsi) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 2 ≤ n →
      0 ≤ ∑ j ∈ Finset.Icc 2 n, ((n : ℝ) + 1 - (j : ℝ)) * modifiedDefect K j := by
  obtain ⟨K, hK, hb⟩ := discrete_lower_of_upper h
  refine ⟨K, hK, fun n hn => ?_⟩
  simp only [modifiedDefect, mul_add, Finset.sum_add_distrib]
  have hd := hb n hn
  unfold discreteSignal at hd
  linarith only [hd, defect_correction_lower hn hK]

end AttackOnTPC.RHTPC
