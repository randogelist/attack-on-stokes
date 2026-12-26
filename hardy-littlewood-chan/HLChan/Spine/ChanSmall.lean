import HLChan.Spine.ChanEndpoints

/-!
# The centered small-divisor term

One complete period of the divisibility indicator has mass `rootCount s q`.
Deleting whole periods bounds every prefix discrepancy by that mass.
Partial summation then costs at most twice the largest logarithmic weight.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical

namespace MasterPackage.HardyLittlewood.ChanEndpoints

private def hit (s : Finset ℕ) (q n : ℕ) : ℝ :=
  if q ∣ tupleProduct s n then 1 else 0

private theorem hit_period (s : Finset ℕ) (q n : ℕ) :
    hit s q (q + n) = hit s q n := by
  have hn : Nat.ModEq q (q + n) n := Nat.add_modEq_right_iff.mpr (dvd_refl q)
  have he : Nat.ModEq q (tupleProduct s (q + n)) (tupleProduct s n) := by
    unfold tupleProduct
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (Nat.ModEq.refl (n := q) 1)
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact ((hn.add_right 1).add_right a).mul ih
  simp only [hit, he.dvd_iff (dvd_refl q)]

/-- Rotate the period from starts 0,...,q-1 to starts 1,...,q. -/
private theorem hit_mass (s : Finset ℕ) (q : ℕ) :
    (∑ i ∈ Finset.range q, hit s q (i + 1)) = (rootCount s q : ℝ) := by
  have hfull : (∑ i ∈ Finset.range q, hit s q i) = (rootCount s q : ℝ) := by
    unfold hit rootCount
    rw [← Finset.sum_filter (s := Finset.range q) (p := fun i => q ∣ tupleProduct s i)
      (f := fun _ => (1 : ℝ)), Finset.sum_const, nsmul_eq_mul, mul_one]
  have h0 : hit s q q = hit s q 0 := by
    simpa only [Nat.add_zero] using hit_period s q 0
  have h := Finset.sum_range_succ' (hit s q) q
  rw [Finset.sum_range_succ, hfull, h0] at h
  exact add_right_cancel h.symm

private theorem periodic_discrepancy {q : ℕ} (hq : 0 < q) (f : ℕ → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hp : ∀ i, f (q + i) = f i)
    {A : ℝ} (hA : (∑ i ∈ Finset.range q, f i) = A) (n : ℕ) :
    |∑ i ∈ Finset.range n, (f i - A / (q : ℝ))| ≤ A := by
  let S (m : ℕ) := ∑ i ∈ Finset.range m, (f i - A / (q : ℝ))
  have hmass : (q : ℝ) * (A / (q : ℝ)) = A := mul_div_cancel₀ _ (by positivity)
  have hzero : S q = 0 := by
    unfold S
    rw [Finset.sum_sub_distrib, hA, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, hmass, sub_self]
  have hstep (m : ℕ) : S (q + m) = S m := by
    unfold S at hzero ⊢
    rw [Finset.sum_range_add, hzero, zero_add]
    simp only [hp]
  have hred (k : ℕ) : S (n % q + q * k) = S (n % q) := by
    induction k with
    | zero => rw [Nat.mul_zero, Nat.add_zero]
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_comm (n % q + q * k) q, hstep, ih]
  have hmod := hred (n / q)
  rw [Nat.mod_add_div] at hmod
  change |S n| ≤ A
  rw [hmod]
  unfold S
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm := (Nat.mod_lt n hq).le
  have hpos : 0 ≤ ∑ i ∈ Finset.range (n % q), f i :=
    Finset.sum_nonneg fun i _ => hf i
  have hle : (∑ i ∈ Finset.range (n % q), f i) ≤ A :=
    (Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.range_mono hm)
      (fun i _ _ => hf i)).trans_eq hA
  have ha : 0 ≤ A := hpos.trans hle
  have hd : 0 ≤ A / (q : ℝ) := by positivity
  have ht : ((n % q : ℕ) : ℝ) * (A / (q : ℝ)) ≤ A :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hd).trans_eq hmass
  have ht0 : 0 ≤ ((n % q : ℕ) : ℝ) * (A / (q : ℝ)) := by positivity
  exact abs_le.mpr ⟨by linarith only [hpos, ht], by linarith only [hle, ht0]⟩

private theorem hit_discrepancy (s : Finset ℕ) {q : ℕ} (hq : 0 < q) (n : ℕ) :
    |∑ i ∈ Finset.Icc 1 n, (hit s q i - (rootCount s q : ℝ) / (q : ℝ))| ≤
      (rootCount s q : ℝ) := by
  have he (f : ℕ → ℝ) : (∑ i ∈ Finset.Icc 1 n, f i) =
      ∑ i ∈ Finset.range n, f (i + 1) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun i _ => congrArg f (Nat.add_comm 1 i)
  rw [he]
  refine periodic_discrepancy hq (fun i => hit s q (i + 1)) ?_ ?_ (hit_mass s q) n
  · intro i
    change 0 ≤ hit s q (i + 1)
    unfold hit
    split <;> norm_num
  · intro i
    change hit s q (q + i + 1) = hit s q (i + 1)
    rw [Nat.add_assoc, hit_period]

/-- Finite partial summation for a nondecreasing weight vanishing at zero. -/
private theorem weighted_discrepancy (w f : ℕ → ℝ) (hw : Monotone w) (h0 : w 0 = 0)
    {R : ℝ} (hp : ∀ i, |∑ n ∈ Finset.Icc 1 i, f n| ≤ R) (x : ℕ) :
    |∑ n ∈ Finset.Icc 1 x, w n * f n| ≤ 2 * w x * R := by
  let P (i : ℕ) := ∑ n ∈ Finset.Icc 1 i, f n
  let T (i : ℕ) := ∑ n ∈ Finset.Icc 1 i, w n * f n
  have hrem (i : ℕ) : |T i - w i * P i| ≤ w i * R := by
    induction i with
    | zero => simp [T, P, h0, Finset.Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1)]
    | succ i ih =>
      have hd : 0 ≤ w (i + 1) - w i := sub_nonneg.mpr (hw (Nat.le_succ i))
      have he : T (i + 1) - w (i + 1) * P (i + 1) =
          (T i - w i * P i) + -((w (i + 1) - w i) * P i) := by
        simp only [T, P, Finset.sum_Icc_succ_top (show 1 ≤ i + 1 by omega)]
        ring
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_nonneg hd]
      refine (add_le_add ih (mul_le_mul_of_nonneg_left (hp i) hd)).trans_eq ?_
      ring
  have hx : 0 ≤ w x := h0 ▸ hw (Nat.zero_le x)
  change |T x| ≤ _
  calc
    |T x| = |T x - w x * P x + w x * P x| := by rw [sub_add_cancel]
    _ ≤ |T x - w x * P x| + |w x * P x| := abs_add_le _ _
    _ ≤ w x * R + w x * R := by
      rw [abs_mul, abs_of_nonneg hx]
      exact add_le_add (hrem x) (mul_le_mul_of_nonneg_left (hp x) hx)
    _ = _ := by ring

private theorem weight_mono (s : Finset ℕ) (x : ℕ) : Monotone (weight s x) := by
  have hn (n h : ℕ) : 0 ≤ Real.log ((n + 1 + h : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 + h by omega))
  intro i j hij
  unfold weight
  by_cases hi : cut x < i
  · rw [if_pos hi, if_pos (hi.trans_le hij)]
    refine Finset.prod_le_prod (fun h _ => hn i h) ?_
    intro h _
    refine Real.log_le_log ?_ ?_
    · exact_mod_cast (show 0 < i + 1 + h by omega)
    · exact_mod_cast (show i + 1 + h ≤ j + 1 + h by omega)
  · rw [if_neg hi]
    split
    · exact Finset.prod_nonneg fun h _ => hn j h
    · exact le_rfl

private theorem small_error_sum (x : ℕ) (s : Finset ℕ) :
    smallError s x =
      ∑ q ∈ Finset.Icc 1 (cut x), muR q *
        ∑ n ∈ Finset.Icc 1 x, weight s x n *
          (hit s q n - (rootCount s q : ℝ) / (q : ℝ)) := by
  have htr (n : ℕ) : truncated (cut x) (tupleProduct s n) =
      ∑ q ∈ Finset.Icc 1 (cut x), muR q * hit s q n := by
    unfold truncated
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro q _
    by_cases h : q ∣ tupleProduct s n <;> simp [hit, h]
  unfold smallError smallMain
  simp_rw [htr, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro q _
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro n _
  ring

/-- Center each small modulus at its actual root density. Only squarefree
moduli require a root-count estimate, since all other coefficients vanish. -/
theorem small_error_le (x : ℕ) (s : Finset ℕ) (W R : ℝ) (hW : 0 ≤ W) (hR : 0 ≤ R)
    (hw : ∀ n ∈ Finset.Icc 1 x, |weight s x n| ≤ W)
    (hr : ∀ q ∈ Finset.Icc 1 (cut x), Squarefree q → (rootCount s q : ℝ) ≤ R) :
    |smallError s x| ≤ 2 * W * R * (cut x : ℝ) := by
  have h0 : weight s x 0 = 0 := by simp [weight]
  have hx : weight s x x ≤ W := by
    by_cases hz : x = 0
    · rw [hz] at h0 ⊢
      exact h0.le.trans hW
    · exact (le_abs_self _).trans (hw x (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  rw [small_error_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Finset.Icc 1 (cut x), 2 * W * R := by
      refine Finset.sum_le_sum ?_
      intro q hq
      by_cases hsf : Squarefree q
      · have hp : 0 < q := (Finset.mem_Icc.mp hq).1
        have hμ : |muR q| = 1 := by
          simp [muR, ArithmeticFunction.moebius_apply_of_squarefree hsf, abs_pow]
        rw [abs_mul, hμ, one_mul]
        refine (weighted_discrepancy (weight s x)
          (fun n => hit s q n - (rootCount s q : ℝ) / (q : ℝ))
          (weight_mono s x) h0 (hit_discrepancy s hp) x).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2))
          (hr q hq hsf) (by positivity) (by positivity)
      · have hμ : muR q = 0 := by
          simp [muR, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]
        rw [hμ, zero_mul, abs_zero]
        positivity
    _ = _ := by
      have hc : (Finset.Icc 1 (cut x)).card = cut x := by simp [Nat.card_Icc]
      rw [Finset.sum_const, hc, nsmul_eq_mul, mul_comm]

end MasterPackage.HardyLittlewood.ChanEndpoints
