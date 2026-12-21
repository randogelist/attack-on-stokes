import QQRH_PartB.Spine.Score

/-! Arithmetic propagation of the individual interval errors in §04. -/

namespace QQRHPrimeRootArithmetic.PartB
noncomputable section

def center (m h : ℕ) (b : Bool) : ℝ := (centerParam m h b : ℝ)
def heatTime (h : ℕ) : ℝ := (timeParam h : ℝ)

def exactMain (m h : ℕ) (b : Bool) : ℝ :=
  Real.exp (center m h b / 2 + heatTime h / 4)

def exactPrime (m h : ℕ) (b : Bool) (p : ℕ) : ℝ :=
  Real.log p * Real.exp (-((Real.log p - center m h b) ^ 2) / (4 * heatTime h)) /
    Real.sqrt (4 * Real.pi * heatTime h * p)

def raw (m h : ℕ) (b : Bool) : ℝ :=
  exactMain m h b - 1 / 2 - ∑ p ∈ fullPrimes m, exactPrime m h b p

open Enclosure

def accurate (s : ℕ) (f : ℕ → Option Bounds) (x : ℝ) : Prop :=
  succeeds s f ∧ |(rounded s f : ℝ) - (s : ℝ) * x| ≤ 1

/-- Formal input R. For each term the search terminates and the first
    acceptable interval gives at most one unit of scaled error. -/
def TermRounding : Prop :=
  ∀ m : ℕ, 1024 ≤ m → ∀ h ∈ widths m, ∀ b : Bool,
    accurate (scale m) (mainTerm (timeParam h) (centerParam m h b)) (exactMain m h b) ∧
    ∀ p ∈ fullPrimes m, accurate (scale m)
      (primeTerm (timeParam h) (centerParam m h b) p) (exactPrime m h b p)

private theorem scale_mul (m : ℕ) : scale m = 2 ^ (4 * m ^ 2) * 64 := by
  unfold scale
  rw [pow_add] <;> norm_num

private theorem scale_half (m : ℕ) :
    (((scale m : ℤ) / 2 : ℤ) : ℝ) = (scale m : ℝ) / 2 := by
  have he : ((scale m : ℤ) / 2) * 2 = (scale m : ℤ) := by
    rw [scale_mul]
    push_cast
    omega
  have hh := congrArg (fun z : ℤ => (z : ℝ)) he
  try dsimp only at hh
  push_cast at hh
  linarith

private theorem count_le (m : ℕ) (hm : 1024 ≤ m) :
    1 + ((fullPrimes m).card : ℝ) ≤ (scale m : ℝ) * (1 / 32) := by
  let X : ℕ := 2 ^ (4 * m ^ 2)
  have hc : (fullPrimes m).card ≤ X + 1 := by
    unfold fullPrimes
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hx : 2 ≤ X := by
    dsimp [X]
    have hpos : 0 < 4 * m ^ 2 := by
      have : 0 < m := by omega
      positivity
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 4 * m ^ 2 from hpos)
  have hi : 32 * (1 + (fullPrimes m).card) ≤ scale m := by
    rw [scale_mul]
    change 32 * (1 + (fullPrimes m).card) ≤ X * 64
    omega
  have hr : (32 : ℝ) * (1 + ((fullPrimes m).card : ℝ)) ≤ scale m := by
    exact_mod_cast hi
  linarith

theorem rounding_le (R : TermRounding) {m h : ℕ} (hm : 1024 ≤ m)
    (hh : h ∈ widths m) (b : Bool) :
    |(sample m h b : ℝ) - (scale m : ℝ) * raw m h b| ≤ (scale m : ℝ) * (1 / 32) := by
  let a := (rounded (scale m) (mainTerm (timeParam h) (centerParam m h b)) : ℝ) -
    (scale m : ℝ) * exactMain m h b
  let f := fun p : ℕ =>
    (rounded (scale m) (primeTerm (timeParam h) (centerParam m h b) p) : ℝ) -
      (scale m : ℝ) * exactPrime m h b p
  have ha : |a| ≤ 1 := (R m hm h hh b).1.2
  have hf : |∑ p ∈ fullPrimes m, f p| ≤ ((fullPrimes m).card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ fullPrimes m, |f p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ fullPrimes m, (1 : ℝ) :=
        Finset.sum_le_sum fun p hp => ((R m hm h hh b).2 p hp).2
      _ = _ := by simp
  have eq : (sample m h b : ℝ) - (scale m : ℝ) * raw m h b =
      a - ∑ p ∈ fullPrimes m, f p := by
    simp only [sample, sampleOn, raw, a, f, Int.cast_sub, Int.cast_sum, scale_half,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [eq]
  calc
    _ ≤ |a| + |∑ p ∈ fullPrimes m, f p| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        abs_add_le a (-(∑ p ∈ fullPrimes m, f p))
    _ ≤ _ := (add_le_add ha hf).trans (count_le m hm)

end
end QQRHPrimeRootArithmetic.PartB
