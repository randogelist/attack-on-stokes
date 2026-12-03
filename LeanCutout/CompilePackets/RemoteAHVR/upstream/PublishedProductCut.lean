import PrimitiveCharacterRate
import ClassPsiInput
import ProductLower

noncomputable section

namespace PublishedProductCut

open NativeCharacterRate NativeGRHCyclotomic

/-- Apply the primitive-character explicit formula with the supplied zero-location theorem. -/
theorem primitiveCharacterBounds (hLine : PrimitiveLine) : PrimitiveCharacterBounds := by
  intro q _ χ hp
  obtain ⟨C, hC, hbound⟩ := primitive_character_error hLine χ hp
  refine ⟨C, hC, ?_⟩
  intro x hx
  by_cases hχ : χ = 1
  · simpa [hχ] using hbound x hx
  · simpa [hχ] using hbound x hx

theorem classPsiEstimate (hLine : PrimitiveLine) (M : ℕ) [NeZero M] : NativeGRHRate.ClassPsiEstimate M :=
  classPsiEstimate_of_primitive (primitiveCharacterBounds hLine) M

/-- All integer cutoffs for the product in the class of one at modulus j!. -/
theorem factorialProductLower (hLine : PrimitiveLine) (j : ℕ) (hj : 3 ≤ j) :
    ProductLower j.factorial ((1/2 : ℝ) + 1/(2*(j : ℝ))) := by
  have hjr : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hj0 : (0 : ℝ) < j := by linarith
  letI : NeZero j.factorial := ⟨Nat.factorial_ne_zero j⟩
  exact productLower_of_classPsi _ (by positivity) (classPsiEstimate hLine _)

/-- The same finite product sampled at fourth powers, with the explicit exponent. -/
theorem fourthPowerProductLower (hLine : PrimitiveLine) (j : ℕ) (hj : 3 ≤ j) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 1 ≤ m →
      (((m^4 : ℕ) : ℝ)^2 - 1)/(2*(Nat.totient j.factorial : ℝ)) -
      K * ((m^4 : ℕ) : ℝ)^((3/2 : ℝ) + 1/(2*(j : ℝ))) ≤
      Real.log (product j.factorial (m^4)) := by
  obtain ⟨K,hK,h⟩ := factorialProductLower hLine j hj
  refine ⟨K,hK,?_⟩
  intro m hm
  have hn : 1 ≤ m^4 := Nat.one_le_of_lt (pow_pos (by omega : 0 < m) 4)
  have he : (1 : ℝ) + (1/2 + 1/(2*(j : ℝ))) = 3/2 + 1/(2*(j : ℝ)) := by ring
  simpa only [he] using h (m^4) hn

end PublishedProductCut

end

#print axioms PublishedProductCut.fourthPowerProductLower
