import AttackOnTPC.RHTPC.Spine.ExplicitMargin

/-!
# Double summation by parts for the discrete logarithmic integral

Eventual positivity of the twice summed discrepancy is enough for the
finite comparison. All initial terms cost at most a fixed linear error.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

def primeLogDefect (j : ℕ) : ℝ :=
  1 - Real.log j * (if j.Prime then (1 : ℝ) else 0)

def discreteSignal (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 n, ((n : ℝ) + 1 - (j : ℝ)) * primeLogDefect j

def DiscreteMargin : Prop :=
  _root_.RiemannHypothesis → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) * Real.sqrt n ≤ discreteSignal n

private def primitiveSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 n, primeLogDefect j

private def logGap (n : ℕ) : ℝ := logCount n - (primeCount n : ℝ)

private def w (n : ℕ) : ℝ := (Real.log n)⁻¹

private def dropW (n : ℕ) : ℝ := w n - w (n+1)

private def firstRem (n : ℕ) : ℝ :=
  logGap n - w n * primitiveSum n - dropW n * (discreteSignal n - primitiveSum n)

private def secondRem (n : ℕ) : ℝ := logSignal n - w n * discreteSignal n

private theorem sum_step (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Icc 2 (n+1), f j) = (∑ j ∈ Finset.Icc 2 n, f j) + f (n+1) := by
  have he : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [he, Finset.sum_insert (by simp), add_comm]

private theorem primitive_step {n : ℕ} (hn : 2 ≤ n) :
    primitiveSum (n+1) = primitiveSum n + primeLogDefect (n+1) :=
  sum_step primeLogDefect hn

private theorem discrete_step {n : ℕ} (hn : 2 ≤ n) :
    discreteSignal (n+1) = discreteSignal n + primitiveSum (n+1) := by
  unfold discreteSignal
  rw [sum_step _ hn, primitive_step hn, ← add_assoc]
  unfold primitiveSum
  rw [← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · ring

private theorem gap_sum (n : ℕ) :
    logGap n = ∑ j ∈ Finset.Icc 2 n, w j * primeLogDefect j := by
  have hp : (primeCount n : ℝ) =
      ∑ j ∈ Finset.Icc 2 n, (if j.Prime then (1 : ℝ) else 0) := by
    rw [← Finset.sum_filter]
    simp [primeCount]
  rw [logGap, hp, logCount, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h2 := (Finset.mem_Icc.mp hj).1
  have hl : 0 < Real.log j := Real.log_pos (by exact_mod_cast (show 1 < j by omega))
  rw [w, primeLogDefect, mul_sub, mul_one, ← mul_assoc, inv_mul_cancel₀ hl.ne', one_mul]

private theorem gap_step {n : ℕ} (hn : 2 ≤ n) :
    logGap (n+1) = logGap n + w (n+1) * primeLogDefect (n+1) := by
  rw [gap_sum, gap_sum, sum_step _ hn]

private theorem signal_step {n : ℕ} (hn : 2 ≤ n) :
    logSignal (n+1) = logSignal n + logGap (n+1) :=
  sum_step logGap hn

private theorem inv_log_convex {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbc : b ≤ c) (hd : c-b ≤ b-a) : b⁻¹ - c⁻¹ ≤ a⁻¹ - b⁻¹ := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  calc
    _ = (c-b) * (b⁻¹*c⁻¹) := by field_simp <;> ring
    _ ≤ (b-a) * (a⁻¹*b⁻¹) := by
      have hprod : b⁻¹*c⁻¹ ≤ a⁻¹*b⁻¹ :=
        mul_le_mul (inv_anti₀ ha hab) (inv_anti₀ hb hbc)
          (inv_nonneg.mpr hc.le) (inv_nonneg.mpr ha.le)
      exact mul_le_mul hd hprod (by positivity) (sub_nonneg.mpr hab)
    _ = _ := by field_simp <;> ring

private theorem drop_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ dropW n ∧ dropW (n+1) ≤ dropW n := by
  have ha : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hab : Real.log n ≤ Real.log (n+1 : ℕ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.le_succ n))
  have hbc : Real.log (n+1 : ℕ) ≤ Real.log (n+1+1 : ℕ) :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.le_succ (n+1)))
  exact ⟨sub_nonneg.mpr (inv_anti₀ ha hab),
    inv_log_convex ha hab hbc ((logWeight_step (n := n+1) (by omega)).2.trans
      (logWeight_step (n := n) (by omega)).1)⟩

private theorem first_step {n : ℕ} (hn : 2 ≤ n) :
    firstRem (n+1) = firstRem n + (dropW n - dropW (n+1)) * discreteSignal n := by
  unfold firstRem
  rw [gap_step hn, discrete_step hn, primitive_step hn]
  unfold dropW
  ring

private theorem second_step {n : ℕ} (hn : 2 ≤ n) :
    secondRem (n+1) = secondRem n + firstRem n + 2 * dropW n * discreteSignal n := by
  unfold secondRem firstRem
  rw [signal_step hn, gap_step hn, discrete_step hn, primitive_step hn]
  unfold dropW
  ring

theorem logSignal_of_discrete_nonneg
    (h : ∀ᶠ n : ℕ in atTop, 0 ≤ discreteSignal n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (Real.log n)⁻¹ * discreteSignal n - K * (n : ℝ) ≤ logSignal n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop (2 : ℕ)))
  let K := 1 + |firstRem N| + |secondRem N|
  have hK : 0 < K := by
    unfold K
    positivity
  have hbase : -K ≤ firstRem N ∧ -(K * (N : ℝ)) ≤ secondRem N := by
    have hN2 := (hN N le_rfl).2
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have h2 := mul_le_mul_of_nonneg_left h1 hK.le
    unfold K at h2 ⊢
    constructor
    · linarith only [neg_le_abs (firstRem N), abs_nonneg (secondRem N)]
    · linarith only [h2, neg_le_abs (secondRem N), abs_nonneg (firstRem N)]
  have hbound (n : ℕ) (hn : N ≤ n) :
      -K ≤ firstRem n ∧ -(K * (n : ℝ)) ≤ secondRem n := by
    induction n, hn using Nat.le_induction with
    | base => exact hbase
    | succ n hn ih =>
      obtain ⟨hQ, h2⟩ := hN n hn
      obtain ⟨hd, hmono⟩ := drop_bounds h2
      rw [first_step h2, second_step h2, Nat.cast_succ]
      constructor
      · exact ih.1.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hmono) hQ))
      · have hpos : 0 ≤ 2 * dropW n * discreteSignal n :=
          mul_nonneg (mul_nonneg (by norm_num) hd) hQ
        linarith only [ih.1, ih.2, hpos]
  refine ⟨K, hK, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
  have hb := (hbound n hn).2
  unfold secondRem w at hb
  linarith only [hb]

theorem explicitMargin_of_discrete (h : DiscreteMargin) : ExplicitMargin := by
  intro hrh
  obtain ⟨c, hc, hQ⟩ := h hrh
  have hpos : ∀ᶠ n : ℕ in atTop, 0 ≤ discreteSignal n := by
    filter_upwards [hQ] with n hn
    exact le_trans (by positivity) hn
  obtain ⟨K, hK, hb⟩ := logSignal_of_discrete_nonneg hpos
  have hc2 : 0 < c / 2 := by positivity
  have hs := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (div_pos hc2 hK)
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hs
  obtain ⟨N, hN⟩ := exists_nat_gt Y
  refine ⟨c/2, hc2, ?_⟩
  filter_upwards [hb, hQ, eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ)]
    with n hn hqn hx h2
  have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have he := hY (n : ℝ) (hN.le.trans (Nat.cast_le.mpr hx))
  change ‖Real.log n‖ ≤ c / 2 / K * ‖(n : ℝ) ^ (1 / 2 : ℝ)‖ at he
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg hl.le,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), div_mul_eq_mul_div] at he
  have herr := mul_le_mul_of_nonneg_left ((le_div_iff₀ hK).mp he) (Nat.cast_nonneg (α := ℝ) n)
  have hmain := mul_le_mul_of_nonneg_left hn hl.le
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul] at hmain
  linarith only [hmain, herr, hqn]

end AttackOnTPC.RHTPC
