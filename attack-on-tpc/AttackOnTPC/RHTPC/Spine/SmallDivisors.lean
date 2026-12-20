import AttackOnTPC.RHTPC.Spine.Definitions

/-!
# Small divisors in the shifted prime mass

The prime starts exclude 2, so every contributing modulus is odd.
Switching the finite sums separates the arithmetic coefficient from
the discrepancy of the prime rows in the residue class −2.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def smallModuli (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (X+2)).filter (fun d => d^3 ≤ X+2 ∧ Odd d)

def row (X d : ℕ) : ℝ :=
  ∑ p ∈ (starts X).filter (fun p => d ∣ p+2), Real.log p

def mainCoeff (X : ℕ) : ℝ :=
  -(∑ d ∈ smallModuli X, mob d * Real.log d / (Nat.totient d : ℝ))

def bvError (X : ℕ) : ℝ :=
  ∑ d ∈ smallModuli X, Real.log d * |row X d - (X : ℝ) / (Nat.totient d : ℝ)|

/-- For an odd prime start the small divisors are exactly the moduli whose row contains it. -/
theorem smallDivisors_eq_filter {X p : ℕ} (hp : p ∈ starts X) :
    smallDivisors X p = (smallModuli X).filter (fun d => d ∣ p+2) := by
  unfold starts at hp
  obtain ⟨hpI, hprime⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hpI
  have hpodd : Odd (p+2) := (hprime.odd_of_ne_two (by omega)).add_even even_two
  ext d
  simp only [smallDivisors, smallModuli, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨hd, hcut⟩
    have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hdle := Nat.le_of_dvd (by omega : 0 < p+2) hdvd
    have hdodd : Odd d := by
      obtain ⟨k, hk⟩ := hdvd
      rw [hk] at hpodd
      exact (Nat.odd_mul.mp hpodd).1
    exact ⟨⟨⟨hdpos, by omega⟩, hcut, hdodd⟩, hdvd⟩
  · rintro ⟨⟨_, hcut, _⟩, hdvd⟩
    exact ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hcut⟩

/-- Switch from prime starts to odd residue-class rows without any asymptotic estimate. -/
theorem smallMain_switched (X : ℕ) :
    smallMain X = -(∑ d ∈ smallModuli X, mob d * Real.log d * row X d) := by
  unfold smallMain
  apply congrArg Neg.neg
  calc
    _ = ∑ p ∈ starts X, ∑ d ∈ smallModuli X,
        if d ∣ p+2 then mob d * Real.log d * Real.log p else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [smallDivisors_eq_filter hp, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [mul_comm (Real.log p)]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [row, Finset.mul_sum, Finset.sum_filter]

/-- The signed difference from the totient main term is an exact weighted sum. -/
theorem smallMain_sub_mainCoeff (X : ℕ) :
    smallMain X - mainCoeff X * (X : ℝ) =
      ∑ d ∈ smallModuli X, -(mob d * Real.log d) *
        (row X d - (X : ℝ) / (Nat.totient d : ℝ)) := by
  rw [smallMain_switched, mainCoeff, neg_mul, Finset.sum_mul,
    ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [div_eq_mul_inv]
  ring

/-- A finite discrepancy inequality. No distribution theorem is assumed. -/
theorem smallMain_discrepancy (X : ℕ) :
    |smallMain X - mainCoeff X * (X : ℝ)| ≤ bvError X := by
  rw [smallMain_sub_mainCoeff, bvError]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro d hd
  unfold smallModuli at hd
  have hd1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  have hlog := Real.log_nonneg (by exact_mod_cast hd1 : (1 : ℝ) ≤ d)
  have hm : |mob d| ≤ 1 := by
    unfold mob
    rw [← Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hlog]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hlog hm) (abs_nonneg _)

theorem smallMain_lower (X : ℕ) :
    mainCoeff X * (X : ℝ) - bvError X ≤ smallMain X := by
  have hl := (abs_le.mp (smallMain_discrepancy X)).1
  linarith only [hl]

end AttackOnTPC.RHTPC
