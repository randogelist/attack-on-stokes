import KTheta6N.Spine.S3Pole

/-!
Candidate reduction for the factorial evaluation of the squared-pole product.
No Lean check has been run.  This proves the induction step, reducing the
entire two-parameter identity to the diagonal case K = a.  The diagonal
factorial product remains to be proved.
-/

open Finset

namespace KTheta.SmallStep3.FactorProduct

noncomputable section

def signedProduct (K a : ℕ) : ℚ :=
  ((-1 : ℚ)^K) *
    (∏ i ∈ (Icc 1 K).erase a, ((i : ℚ)^2 - (a : ℚ)^2)) *
    (-(2 * (a : ℚ)))

def factorialValue (K a : ℕ) : ℚ :=
  ((-1 : ℚ)^(K-a)) * ((K+a).factorial : ℚ) *
    ((K-a).factorial : ℚ) / (a : ℚ)

/-- Extending the interval by one new pole multiplies the signed product by
the new squared difference and changes its sign. -/
theorem signedProduct_succ (K a : ℕ) (ha : a ≤ K) :
    signedProduct (K+1) a =
      signedProduct K a * (((K+1 : ℕ) : ℚ)^2 - (a : ℚ)^2) * (-1) := by
  have hset : (Icc 1 (K+1)).erase a = insert (K+1) ((Icc 1 K).erase a) := by
    ext i
    simp only [mem_erase, mem_Icc, mem_insert]
    omega
  have hnot : K+1 ∉ (Icc 1 K).erase a := by
    simp only [mem_erase, mem_Icc, not_and]
    omega
  unfold signedProduct
  rw [hset, Finset.prod_insert hnot, pow_succ]
  ring

/-- The factorial expression satisfies the same recurrence, including the
subtraction in the exponent and in the second factorial. -/
theorem factorialValue_succ (K a : ℕ) (ha : a ≤ K) :
    factorialValue (K+1) a =
      factorialValue K a * (((K+1 : ℕ) : ℚ)^2 - (a : ℚ)^2) * (-1) := by
  have hd : K + 1 - a = (K - a) + 1 := by omega
  have hf : K + 1 + a = (K + a) + 1 := by omega
  unfold factorialValue
  rw [hd, hf]
  simp only [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hcast : ((K - a : ℕ) : ℚ) = (K : ℚ) - (a : ℚ) := by
    exact Nat.cast_sub ha
  rw [hcast]
  ring

/-- A diagonal product formula propagates to every K ≥ a. -/
theorem of_diagonal (a K : ℕ) (haK : a ≤ K)
    (hdiag : signedProduct a a = factorialValue a a) :
    signedProduct K a = factorialValue K a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le haK
  induction d with
  | zero => simpa using hdiag
  | succ d ih =>
      have ha : a ≤ a + d := by omega
      simpa only [Nat.add_succ] using
        calc
          signedProduct ((a+d)+1) a =
              signedProduct (a+d) a * ((((a+d)+1 : ℕ) : ℚ)^2 - (a : ℚ)^2) * (-1) :=
            signedProduct_succ (a+d) a ha
          _ = factorialValue (a+d) a * ((((a+d)+1 : ℕ) : ℚ)^2 - (a : ℚ)^2) * (-1) := by rw [ih ha]
          _ = factorialValue ((a+d)+1) a := (factorialValue_succ (a+d) a ha).symm

/-- A diagonal identity would discharge the existing squared-product input. -/
theorem squaredPoleProductFormula_of_diagonal (K : ℕ)
    (hdiag : ∀ a : ℕ, 1 ≤ a → signedProduct a a = factorialValue a a) :
    KTheta.SmallStep3.Pole.SquaredPoleProductFormula K := by
  intro a ha haK
  exact of_diagonal a K haK (hdiag a ha)

end
end KTheta.SmallStep3.FactorProduct
