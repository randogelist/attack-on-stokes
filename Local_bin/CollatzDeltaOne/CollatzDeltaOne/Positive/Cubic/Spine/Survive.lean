import CollatzDeltaOne.Prefix

/-!
The walk is read from the last bit to the first. Its exponential moment
pays for every first crossing of the upper barrier.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Cubic

open CollatzUniformPrefixBound Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

def survives : {t : ℕ} → Word t → Prop
  | 0, _ => True
  | t+1, w => survives (Fin.tail w) ∧ 16 * wt w ≤ 9 * (t+1) + 16 * 32

private def prepend {n : ℕ} (b : Bool) (w : Word n) : Word (n+1) := Fin.cons b w

private theorem split_sum (n : ℕ) (f : Word (n+1) → ℝ) :
    (∑ w, f w) = ∑ w : Word n, (f (prepend true w) + f (prepend false w)) := by
  let e : Bool × Word n ≃ Word (n+1) := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  rw [← e.sum_comp f, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib] <;> rfl

private def potential {n : ℕ} (w : Word n) : ℝ :=
  (5/4 : ℝ)^(wt w) / (225/199 : ℝ)^n

private theorem potential_lower {n : ℕ} (w : Word n) (k : ℕ)
    (h : 9*n + 16*k ≤ 16 * wt w) :
    (5/4 : ℝ)^k ≤ potential w := by
  unfold potential
  rw [le_div_iff₀ (by positivity)]
  have he : ((5/4 : ℝ)^k * (225/199 : ℝ)^n)^16 ≤ ((5/4 : ℝ)^(wt w))^16 := by
    calc
      _ = ((225/199 : ℝ)^16)^n * (5/4 : ℝ)^(16*k) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          Nat.mul_comm k 16, Nat.mul_comm n 16, mul_comm]
      _ ≤ ((5/4 : ℝ)^9)^n * (5/4 : ℝ)^(16*k) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by norm_num) n) (by positivity)
      _ = (5/4 : ℝ)^(9*n + 16*k) := by rw [pow_add, pow_mul _ 9 n]
      _ ≤ (5/4 : ℝ)^(16 * wt w) := pow_le_pow_right₀ (by norm_num) h
      _ = _ := by rw [Nat.mul_comm, pow_mul]
  by_contra! hlt
  exact (not_lt_of_ge he) (pow_lt_pow_left₀ hlt (by positivity) (by decide))

private theorem potential_step {n : ℕ} (w : Word n) :
    potential (prepend true w) + potential (prepend false w) =
      (2 * (199/200 : ℝ)) * potential w := by
  simp only [potential, prepend, wt, Fin.tail_cons, Fin.cons_zero,
    Bool.toNat_true, Bool.toNat_false, Nat.add_zero, pow_succ]
  field_simp <;> ring

private theorem potential_sum (n : ℕ) :
    (∑ w : Word n, potential w) = (2 : ℝ)^n * (199/200 : ℝ)^n := by
  induction n with
  | zero => simp [potential, wt, Word, Fintype.card_fun]
  | succ n ih =>
    rw [split_sum n, show (∑ w : Word n,
          (potential (prepend true w) + potential (prepend false w))) =
           ∑ w : Word n, (2 * (199/200 : ℝ)) * potential w from
          sum_congr rfl fun w _ => potential_step w,
        ← mul_sum, ih, pow_succ, pow_succ]
    ring

theorem survival_tail (n : ℕ) :
    (∑ w : Word n, if 9*n < 16 * wt w then (1 : ℝ) else 0) ≤
      (2 : ℝ)^n * (199/200 : ℝ)^n := by
  rw [← potential_sum]
  refine sum_le_sum ?_
  intro w _
  split_ifs with h
  · simpa only [pow_zero] using potential_lower w 0 (by omega)
  · unfold potential
    positivity

private def credit {n : ℕ} (w : Word n) : ℝ :=
  if survives w then 1 - potential w / 2 else 0

private theorem credit_child {n : ℕ} (w : Word n) (hw : survives w) (b : Bool) :
    1 - potential (prepend b w) / 2 ≤ credit (prepend b w) := by
  unfold credit
  split_ifs with h
  · exact le_rfl
  · have hbad : 9*(n+1) + 16*32 < 16 * wt (prepend b w) := by
      by_contra! hgood
      apply h
      rw [survives]
      exact ⟨by simpa only [prepend, Fin.tail_cons] using hw, hgood⟩
    -- The barrier stays at 32. Four units of excess already pay the credit.
    have hs : 9*(n+1) + 16*4 ≤ 16 * wt (prepend b w) :=
      (Nat.add_le_add (le_refl _) (by decide : 16*4 ≤ (16*32 : ℕ))).trans hbad.le
    have hl := potential_lower (prepend b w) 4 hs
    have htwo : (2 : ℝ) ≤ (5/4 : ℝ)^4 := by norm_num
    apply sub_nonpos.mpr
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2), one_mul]
    exact htwo.trans hl

private theorem credit_step {n : ℕ} (w : Word n) :
    2 * credit w ≤ credit (prepend true w) + credit (prepend false w) := by
  by_cases hw : survives w
  · have ht := credit_child w hw true
    have hf := credit_child w hw false
    have hp : 0 ≤ potential w := by unfold potential; positivity
    have he : credit w = 1 - potential w / 2 := if_pos hw
    linarith only [ht, hf, hp, he, potential_step w]
  · have hbad (b : Bool) : ¬ survives (prepend b w) := by
      rw [survives]
      simp only [prepend, Fin.tail_cons, hw, false_and, not_false_eq_true]
    simp only [credit, if_neg hw, if_neg (hbad true), if_neg (hbad false)]
    norm_num

private theorem credit_total (n : ℕ) :
    (2 : ℝ)^n / 2 ≤ ∑ w : Word n, credit w := by
  induction n with
  | zero => simp [credit, survives, potential, wt, Word, Fintype.card_fun] <;> norm_num
  | succ n ih =>
    rw [split_sum n]
    calc
      _ = 2 * ((2 : ℝ)^n / 2) := by rw [pow_succ]; ring
      _ ≤ 2 * ∑ w : Word n, credit w := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ∑ w : Word n, 2 * credit w := mul_sum _ _ _
      _ ≤ _ := sum_le_sum fun w _ => credit_step w

theorem survival (n : ℕ) :
    (2 : ℝ)^n / 2 ≤ ∑ w : Word n, if survives w then (1 : ℝ) else 0 := by
  refine (credit_total n).trans (sum_le_sum ?_)
  intro w _
  unfold credit
  split_ifs
  · exact sub_le_self _ (by unfold potential; positivity)
  · exact le_rfl

end CollatzDeltaOne.Positive.Cubic
end
