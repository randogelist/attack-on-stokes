import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBoxOps
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskFinite

/-!
Enclosures of the raw derivatives of the Euler–Maclaurin bracket at a.
The input v encloses the reciprocal of a - 1. Each Bernoulli coefficient
and its fixed denominator are rounded together in one operation.
-/

noncomputable section
namespace BKQ

private theorem bracket_nat_covers (n : ℕ) :
    (DBox.rat (n : ℤ) 0 1).Covers (n : ℂ) := by
  simpa only [Int.cast_natCast] using DBox.int_covers (n : ℤ)

private theorem rise_above_degree (a : ℂ) (r n : ℕ) (hn : r < n) :
    emRiseD a r n = 0 := by
  induction r generalizing n with
  | zero => rw [emRiseD, if_neg (show n ≠ 0 by omega)]
  | succ r ih =>
    rw [emRiseD, ih n (by omega), ih (n-1) (by omega), mul_zero, mul_zero, add_zero]

/-- Skip derivatives above the degree and the zero multiplier at order zero. -/
private def bracketRise (u : DBox) (r n : ℕ) : DBox :=
  match r with
  | 0 => if n = 0 then DBox.one else DBox.zero
  | r + 1 =>
    if r + 1 < n then DBox.zero else
      ((u.add (DBox.rat (r : ℤ) 0 1)).mul (bracketRise u r n)).add
        (if n = 0 then DBox.zero else
          (DBox.rat (n : ℤ) 0 1).mul (bracketRise u r (n-1)))

private theorem bracketRise_covers (u : DBox) (a : ℂ) (ha : u.Covers a) (r n : ℕ) :
    (bracketRise u r n).Covers (emRiseD a r n) := by
  induction r generalizing n with
  | zero =>
    rw [bracketRise, emRiseD]
    by_cases hn : n = 0
    · simpa only [if_pos hn] using DBox.one_covers
    · simpa only [if_neg hn] using DBox.zero_covers
  | succ r ih =>
    by_cases hn : r + 1 < n
    · rw [bracketRise, if_pos hn, rise_above_degree a (r+1) n hn]
      exact DBox.zero_covers
    rw [bracketRise, if_neg hn, emRiseD]
    refine ((ha.add (bracket_nat_covers r)).mul (ih n)).add ?_
    by_cases hz : n = 0
    · rw [if_pos hz, hz, Nat.cast_zero, zero_mul]
      exact DBox.zero_covers
    · rw [if_neg hz]
      exact (bracket_nat_covers n).mul (ih (n-1))

private def bracketDenom (j : ℕ) : ℕ :=
  (emEven j).den * ((2*j).factorial * 16^(2*j-1))

private def bracketCoeff (j : ℕ) : DBox :=
  DBox.rat (emEven j).num 0 (bracketDenom j : ℤ)

private theorem bracketCoeff_covers (j : ℕ) :
    (bracketCoeff j).Covers
      ((emEven j : ℂ) / (((2*j).factorial : ℂ) * 16^(2*j-1))) := by
  have hd : 0 < bracketDenom j := by
    unfold bracketDenom
    exact Nat.mul_pos (emEven j).den_pos
      (Nat.mul_pos (Nat.factorial_pos (2*j)) (pow_pos (by norm_num : (0 : ℕ) < 16) _))
  have hv := DBox.real_covers (emEven j).num (bracketDenom j : ℤ) (by exact_mod_cast hd)
  have he : (emEven j : ℂ) / (((2*j).factorial : ℂ) * 16^(2*j-1)) =
      ((emEven j).num : ℂ) / ((bracketDenom j : ℤ) : ℂ) := by
    rw [Rat.cast_def, div_div]
    unfold bracketDenom
    push_cast <;> rfl
  rw [he]
  exact hv

private def bracketTerm (u : DBox) (n j : ℕ) : DBox :=
  (bracketCoeff j).mul (bracketRise u (2*j-1) n)

private theorem bracketTerm_covers (u : DBox) (a : ℂ) (ha : u.Covers a) (n j : ℕ) :
    (bracketTerm u n j).Covers
      ((emEven j : ℂ) * emRiseD a (2*j-1) n /
        (((2*j).factorial : ℂ) * 16^(2*j-1))) := by
  have hv := (bracketCoeff_covers j).mul (bracketRise_covers u a ha (2*j-1) n)
  rw [div_mul_eq_mul_div] at hv
  exact hv

private def bracketHalf (n : ℕ) : DBox :=
  if n = 0 then DBox.rat 1 0 2 else DBox.zero

private theorem bracketHalf_covers (n : ℕ) :
    (bracketHalf n).Covers (if n = 0 then 1 / 2 else 0) := by
  by_cases hn : n = 0
  · simpa [bracketHalf, hn] using DBox.real_covers 1 2 (by norm_num)
  · simpa [bracketHalf, hn] using DBox.zero_covers

private def bracketPole (v : DBox) (n : ℕ) : DBox :=
  (DBox.rat (16 * (-1 : ℤ)^n * (n.factorial : ℤ)) 0 1).mul (v.pow (n+1))

private theorem bracketPole_covers (v : DBox) (a : ℂ) (hv : v.Covers ((a-1)⁻¹)) (n : ℕ) :
    (bracketPole v n).Covers (16 * (-1 : ℂ)^n * (n.factorial : ℂ) / (a - 1)^(n+1)) := by
  have ht := (DBox.int_covers (16 * (-1 : ℤ)^n * (n.factorial : ℤ))).mul (hv.pow (n+1))
  rw [div_eq_mul_inv, ← inv_pow]
  push_cast at ht
  exact ht

private theorem bracket_sum_shift (g : ℕ → ℂ) :
    (∑ j ∈ Finset.Icc 1 6, g j) = ∑ i ∈ Finset.range 6, g (i+1) := by
  have hI : Finset.Icc (1 : ℕ) 6 = Finset.Ico 1 (6+1) := by
    ext j
    rw [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_eq_sub _ (show (1 : ℕ) ≤ 6+1 by omega),
    Finset.sum_range_one, Finset.sum_range_succ', add_sub_cancel_right]

/-- Raw derivative of order n, before division by n! in the Taylor coefficient. -/
def boxBracket (u v : DBox) (n : ℕ) : DBox :=
  ((bracketHalf n).add (bracketPole v n)).add
    (DBox.sum (fun i => bracketTerm u n (i+1)) 6)

theorem boxBracket_covers (u v : DBox) (a : ℂ) (ha : u.Covers a)
    (hv : v.Covers ((a-1)⁻¹)) (n : ℕ) :
    (boxBracket u v n).Covers (emBracketD a n) := by
  unfold boxBracket emBracketD
  rw [bracket_sum_shift]
  refine ((bracketHalf_covers n).add (bracketPole_covers v a hv n)).add ?_
  refine DBox.sum_covers _ _ 6 ?_
  intro i _
  exact bracketTerm_covers u a ha n (i+1)

end BKQ
end
