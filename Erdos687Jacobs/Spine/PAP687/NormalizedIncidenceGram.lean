import Spine.PAP687.RestrictedGramMainAdapter

/-!
PAP-687 prelean: normalization bridge from the raw Ramanujan
Gram to the Gram of centered prime-incidence columns.

For a squarefree modulus d=pq, the product of the two centered
columns contributes the factor 1/d. Consequently the D185
raw main term N/d K_d becomes N/d^2 K_d for the normalized
incidence Gram.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P : Type*} [Fintype P]
variable (primeModulus : P → ℕ)
variable (hprime : ∀ p, Nat.Prime (primeModulus p))

/-- The raw restricted Ramanujan Gram. -/
def papRawRestrictedGram
    (packet : FullCRTBox primeModulus → ℤ → ℝ)
    (S : Finset ℤ) (x y : FullCRTBox primeModulus) : ℝ :=
  restrictedRamanujanGram packet S x y

/-- The Gram after multiplying each raw Ramanujan column by 1/d. -/
def papNormalizedRestrictedGram
    (packet : FullCRTBox primeModulus → ℤ → ℝ)
    (S : Finset ℤ) (x y : FullCRTBox primeModulus) : ℝ :=
  ((papCRTModulus primeModulus : ℝ)⁻¹) *
    papRawRestrictedGram primeModulus packet S x y

/-- The normalized discrepancy relative to the N/d^2 full-box main. -/
def papNormalizedDiscrepancy
    (packet : FullCRTBox primeModulus → ℤ → ℝ)
    (S : Finset ℤ) (x y : FullCRTBox primeModulus) : ℝ :=
  papNormalizedRestrictedGram primeModulus packet S x y -
    papNormalizedFullBoxMain primeModulus S x y

/-- Exact normalized decomposition, keeping the N/d^2 scale. -/
theorem papNormalizedGram_eq_main_add_error
    (packet : FullCRTBox primeModulus → ℤ → ℝ)
    (S : Finset ℤ) (x y : FullCRTBox primeModulus) :
    papNormalizedRestrictedGram primeModulus packet S x y =
      papNormalizedFullBoxMain primeModulus S x y +
        papNormalizedDiscrepancy primeModulus packet S x y := by
  simp [papNormalizedDiscrepancy]

/-- Positivity of the CRT modulus makes the raw-to-normalized
scaling factor well-defined. -/
theorem papCRTModulus_inv_pos :
    0 < (papCRTModulus primeModulus : ℝ)⁻¹ := by
  apply inv_pos.mpr
  exact_mod_cast papCRTModulus_pos primeModulus hprime



/-- The normalized main term is exactly 1/d times the raw
D185 main term. -/
theorem papNormalizedFullBoxMain_eq_scaledRaw
    (S : Finset ℤ) (x y : FullCRTBox primeModulus) :
    papNormalizedFullBoxMain primeModulus S x y =
      (papCRTModulus primeModulus : ℝ)⁻¹ *
        papFullBoxMain primeModulus S x y := by
  rw [papNormalizedFullBoxMain, papFullBoxMain]
  have hmod : (papCRTModulus primeModulus : ℝ) ≠ 0 := by
    exact (ne_of_gt (by exact_mod_cast
      papCRTModulus_pos primeModulus hprime))
  field_simp [hmod]
  ring

/-- The normalized discrepancy is exactly 1/d times the raw
Ramanujan discrepancy. -/
theorem papNormalizedDiscrepancy_eq_scaledRaw
    (packet : FullCRTBox primeModulus → ℤ → ℝ)
    (S : Finset ℤ) (x y : FullCRTBox primeModulus) :
    papNormalizedDiscrepancy primeModulus packet S x y =
      (papCRTModulus primeModulus : ℝ)⁻¹ *
        papRoughGramDiscrepancy primeModulus packet S x y := by
  rw [papNormalizedDiscrepancy, papNormalizedRestrictedGram,
    papRawRestrictedGram, papNormalizedFullBoxMain_eq_scaledRaw]
  rw [papRoughGramDiscrepancy]
  ring

end Erdos687Jacobs.Spine.PAP687
