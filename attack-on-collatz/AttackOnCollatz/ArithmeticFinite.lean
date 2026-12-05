import AttackOnCollatz.ArithmeticWindow

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace AttackOnCollatz

/-- Exact probability of one specified pair, before grouping by its sum. -/
theorem pairWeight_eq_product (X H : ℕ) :
    pairWeight X H = ((primesUpTo X).card : ℝ)⁻¹ * (H : ℝ)⁻¹ := by
  have hc : ((primesUpTo X).product (starts H)).card =
      (primesUpTo X).card * (starts H).card :=
    Finset.card_product _ _
  unfold pairWeight shiftPairs
  rw [hc, starts_card, Nat.cast_mul, mul_inv_rev] <;> ring

/-- Each prime contributes either one admissible shift or no shift to n. -/
theorem windowMass_eq_arithmeticPush (X H n : ℕ) :
    windowMass X H n = arithmeticPush X H (primeInputWeight X) n := by
  classical
  let w : ℝ := ((primesUpTo X).card : ℝ)⁻¹ * (H : ℝ)⁻¹
  have hrow : ∀ p : ℕ,
      (∑ d ∈ starts H, if p+d=n then w else 0) =
        ((primesUpTo X).card : ℝ)⁻¹ * arithmeticShiftKernel H p n := by
    intro p
    by_cases hw : p < n ∧ n ≤ p+H
    · have hmem : n-p ∈ starts H :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [Finset.sum_eq_single (n-p)]
      · simp [show p + (n-p) = n by omega, arithmeticShiftKernel, hw, w]
      · intro d hd hne
        have hnot : p+d ≠ n := by omega
        simp [hnot]
      · intro hnot
        exact (hnot hmem).elim
    · simp only [arithmeticShiftKernel, if_neg hw, mul_zero]
      apply Finset.sum_eq_zero
      intro d hd
      have hd' := Finset.mem_Icc.mp hd
      have hnot : p+d ≠ n := by
        intro he
        exact hw ⟨by omega, by omega⟩
      simp [hnot]
  unfold windowMass shiftPairs
  rw [pairWeight_eq_product]
  change (∑ z ∈ (primesUpTo X).product (starts H),
      if z.1+z.2=n then w else 0) = _
  have hs : (∑ z ∈ (primesUpTo X).product (starts H),
      if z.1+z.2=n then w else 0) =
      ∑ p ∈ primesUpTo X, ∑ d ∈ starts H, if p+d=n then w else 0 :=
    Finset.sum_product (primesUpTo X) (starts H)
      (fun z => if z.1+z.2=n then w else 0)
  rw [hs]
  simp_rw [hrow]
  unfold arithmeticPush
  change (∑ p ∈ (starts X).filter Nat.Prime,
      ((primesUpTo X).card : ℝ)⁻¹ * arithmeticShiftKernel H p n) = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hp' : Nat.Prime p <;> simp [primeInputWeight, hp']

theorem native_primeWindowKernelIdentity : PrimeWindowKernelIdentity := by
  intro X H _ _ n
  exact windowMass_eq_arithmeticPush X H n

def primeLogDeficit (X : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo X, (Real.log (X : ℝ) - Real.log (p : ℝ))

def nonPrimeMangoldtMass (X : ℕ) : ℝ :=
  ∑ m ∈ (starts X).filter (fun m => ¬ Nat.Prime m),
    ArithmeticFunction.vonMangoldt m

theorem primeLogDeficit_nonneg (X : ℕ) : 0 ≤ primeLogDeficit X := by
  unfold primeLogDeficit
  apply Finset.sum_nonneg
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpn := Finset.mem_Icc.mp hp'.1
  apply sub_nonneg.mpr
  exact Real.log_le_log (by exact_mod_cast hp'.2.pos)
    (by exact_mod_cast hpn.2)

theorem primeLogDeficit_eq (X : ℕ) :
    primeLogDeficit X =
      ((primesUpTo X).card : ℝ) * Real.log (X : ℝ) - chebyshevTheta X := by
  unfold primeLogDeficit chebyshevTheta
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

theorem nonPrimeMangoldtMass_nonneg (X : ℕ) : 0 ≤ nonPrimeMangoldtMass X := by
  unfold nonPrimeMangoldtMass
  exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

/-- Remove the nonuniform logarithmic weights without using PNT or RH. -/
theorem primeMangoldtDefect_le_log_budget (X : ℕ) (hX : 2 ≤ X) :
    primeMangoldtDefect X ≤
      |1-chebyshevTheta X/(X : ℝ)| +
        2*primeLogDeficit X/(X : ℝ) + nonPrimeMangoldtMass X/(X : ℝ) := by
  classical
  let P : ℝ := ((primesUpTo X).card : ℝ)
  let L : ℝ := Real.log (X : ℝ)
  let x : ℝ := X
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < X by omega)
  have hp : 0 < P := by dsimp [P]; exact_mod_cast (primes_card_pos hX)
  let f : ℕ → ℝ := fun m => |primeInputWeight X m - mangoldtInputWeight X m|
  have hsplit : (∑ m ∈ primesUpTo X, f m) +
      (∑ m ∈ (starts X).filter (fun m => ¬ Nat.Prime m), f m) =
        primeMangoldtDefect X := by
    exact Finset.sum_filter_add_sum_filter_not (starts X) Nat.Prime f
  have hpoint : ∀ p ∈ primesUpTo X, f p ≤
      |P⁻¹-L/x| + (L-Real.log (p : ℝ))/x := by
    intro p hp'
    have hmem := Finset.mem_filter.mp hp'
    have hpX := (Finset.mem_Icc.mp hmem.1).2
    have hlog : Real.log (p : ℝ) ≤ L := by
      exact Real.log_le_log (by exact_mod_cast hmem.2.pos) (by exact_mod_cast hpX)
    have hnon : 0 ≤ (L-Real.log (p : ℝ))/x :=
      div_nonneg (sub_nonneg.mpr hlog) hx.le
    have hident : f p = |P⁻¹-Real.log (p : ℝ)/x| := by
      simp only [f, primeInputWeight, if_pos hmem.2, mangoldtInputWeight,
        ArithmeticFunction.vonMangoldt_apply_prime hmem.2, P, x]
    rw [hident]
    calc
      _ = |(P⁻¹-L/x) + (L-Real.log (p : ℝ))/x| := by
        congr 1 <;> ring
      _ ≤ |P⁻¹-L/x| + |(L-Real.log (p : ℝ))/x| := abs_add_le _ _
      _ = _ := by rw [abs_of_nonneg hnon]
  have hprime : (∑ p ∈ primesUpTo X, f p) ≤
      P * |P⁻¹-L/x| + primeLogDeficit X/x := by
    calc
      _ ≤ ∑ p ∈ primesUpTo X,
          (|P⁻¹-L/x| + (L-Real.log (p : ℝ))/x) := Finset.sum_le_sum hpoint
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp only [primeLogDeficit, div_eq_mul_inv, Finset.sum_mul, P, L]
  have hnprime : (∑ m ∈ (starts X).filter (fun m => ¬ Nat.Prime m), f m) =
      nonPrimeMangoldtMass X/x := by
    unfold nonPrimeMangoldtMass
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m hm
    have hnot := (Finset.mem_filter.mp hm).2
    have hnon : 0 ≤ (ArithmeticFunction.vonMangoldt m : ℝ)/x :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg hx.le
    change |primeInputWeight X m - mangoldtInputWeight X m| =
      ArithmeticFunction.vonMangoldt m * x⁻¹
    rw [primeInputWeight, if_neg hnot, mangoldtInputWeight, zero_sub, abs_neg]
    change |(ArithmeticFunction.vonMangoldt m : ℝ)/x| = _
    rw [abs_of_nonneg hnon, div_eq_mul_inv]
  have hcenter : P * |P⁻¹-L/x| = |1-P*L/x| := by
    calc
      _ = |P*(P⁻¹-L/x)| := by rw [abs_mul, abs_of_nonneg hp.le]
      _ = _ := by
        congr 1
        field_simp [hp.ne', hx.ne'] <;> ring
  have hdelta : P*L = chebyshevTheta X + primeLogDeficit X := by
    have h := primeLogDeficit_eq X
    change primeLogDeficit X = P*L-chebyshevTheta X at h
    linarith
  have hcenterBound : P * |P⁻¹-L/x| ≤
      |1-chebyshevTheta X/x| + primeLogDeficit X/x := by
    rw [hcenter, hdelta]
    have hn : 0 ≤ primeLogDeficit X/x :=
      div_nonneg (primeLogDeficit_nonneg X) hx.le
    calc
      _ = |(1-chebyshevTheta X/x) + -(primeLogDeficit X/x)| := by
        congr 1 <;> ring
      _ ≤ |1-chebyshevTheta X/x| + |-(primeLogDeficit X/x)| := abs_add_le _ _
      _ = _ := by rw [abs_neg, abs_of_nonneg hn]
  rw [← hsplit]
  calc
    _ ≤ (P*|P⁻¹-L/x| + primeLogDeficit X/x) + nonPrimeMangoldtMass X/x := by
      rw [hnprime]
      exact add_le_add_right hprime _
    _ ≤ (|1-chebyshevTheta X/x| + primeLogDeficit X/x +
          primeLogDeficit X/x) + nonPrimeMangoldtMass X/x :=
      add_le_add_right (add_le_add_right hcenterBound _) _
    _ = _ := by dsimp [x]; ring

end AttackOnCollatz
