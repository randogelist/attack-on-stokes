import OddZetaResearchInputs_uncompiled

/-!
# TRANS_62 — Pearson Pochhammer arithmetic normalization [UNCOMPILED]

Source: Fischler–Lai–Sprang–Zudilin, arXiv:2611.16156v1,
Lemma 3.1 and Proposition 3.2.

The integer-weight normalization is d_n^(s*m)/(prod_i f_(n,i))^2,
where d_n=lcm(1,...,n) and f_(n,i)=n!^(i/n)*(i%n)!.
The determinant algebra is internal. The source moment integrality
and identification of the transformed Hankel entries with the actual
Pochhammer-product functionals remain explicit, separate obligations.
The integer-weight source estimate transports to the rational-weight
receiver by multiplication of its normalizer by D(v)^m.
-/

noncomputable section
open scoped BigOperators
open Polynomial

namespace ZetaOdd.PearsonPochhammer

open ZetaOdd.SOLOBOLO
open ZetaOdd.PearsonPublished
open ZetaOdd.Research

def sourceLCM (n : ℕ) : ℕ :=
  (Finset.range n).lcm (fun i => i + 1)

theorem sourceLCM_pos (n : ℕ) : 0 < sourceLCM n := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr (fun i _ => Nat.succ_ne_zero i)

def blockFactorial (n i : ℕ) : ℕ :=
  n.factorial ^ (i / n) * (i % n).factorial

theorem blockFactorial_pos (n i : ℕ) : 0 < blockFactorial n i :=
  Nat.mul_pos (pow_pos (Nat.factorial_pos n) _) (Nat.factorial_pos _)

def basisLeading (n i : ℕ) : ℚ := (blockFactorial n i : ℚ)⁻¹

theorem basisLeading_pos (n i : ℕ) : 0 < basisLeading n i := by
  unfold basisLeading
  exact inv_pos.mpr (by exact_mod_cast blockFactorial_pos n i)

def risingPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | i + 1 => risingPoly i * (X + C (i : ℝ))

theorem risingPoly_monic (i : ℕ) : (risingPoly i).Monic := by
  induction i with
  | zero => simp [risingPoly]
  | succ i ih =>
    exact ih.mul (Polynomial.monic_X_add_C _)

theorem risingPoly_degree (i : ℕ) : (risingPoly i).natDegree = i := by
  induction i with
  | zero => simp [risingPoly]
  | succ i ih =>
    change (risingPoly i * (X + C (i : ℝ))).natDegree = i + 1
    rw [(risingPoly_monic i).natDegree_mul (Polynomial.monic_X_add_C _),
      ih, Polynomial.natDegree_X_add_C]

/-- The basis U_i from Proposition 3.2. -/
def sourceBasis (n i : ℕ) : Polynomial ℝ :=
  C (basisLeading n i : ℝ) * risingPoly i

def sourceBasisChange (n m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (sourceBasis n i.val).coeff j.val

theorem sourceBasisChange_diag (n m : ℕ) (i : Fin m) :
    sourceBasisChange n m i i = (basisLeading n i.val : ℝ) := by
  have hc : (risingPoly i.val).coeff i.val = 1 := by
    calc
      _ = (risingPoly i.val).coeff (risingPoly i.val).natDegree := by
        rw [risingPoly_degree]
      _ = 1 := by
        rw [Polynomial.coeff_natDegree]
        exact (risingPoly_monic i.val).leadingCoeff
  simp [sourceBasisChange, sourceBasis, Polynomial.coeff_C_mul, hc]

theorem sourceBasisChange_lower (n m : ℕ) :
    (sourceBasisChange n m).IsLowerTriangular := by
  intro i j hij
  have hj : (risingPoly i.val).natDegree < j.val := by
    rw [risingPoly_degree]
    exact hij
  simp [sourceBasisChange, sourceBasis, Polynomial.coeff_C_mul,
    Polynomial.coeff_eq_zero_of_natDegree_lt hj]

def sourceBasisProduct (n m : ℕ) : ℚ :=
  ∏ i : Fin m, basisLeading n i.val

theorem sourceBasisProduct_pos (n m : ℕ) : 0 < sourceBasisProduct n m := by
  unfold sourceBasisProduct
  exact Finset.prod_pos fun i _ => basisLeading_pos n i.val

theorem sourceBasisChange_det (n m : ℕ) :
    (sourceBasisChange n m).det = (sourceBasisProduct n m : ℝ) := by
  rw [Matrix.det_of_isLowerTriangular _ (sourceBasisChange_lower n m)]
  unfold sourceBasisProduct
  change (∏ i : Fin m, sourceBasisChange n m i i) =
    (Rat.castHom ℝ) (∏ i : Fin m, basisLeading n i.val)
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => sourceBasisChange_diag n m i

/-- The exact paper normalizer, written using the product of inverse
factorials; equivalently d_n^(s*m)/(prod_i f_(n,i))^2. -/
def sourceNormalizationInt (D : PublishedPearsonParameters) (m : ℕ) : ℚ :=
  ((sourceLCM D.n : ℚ) ^ D.s) ^ m * sourceBasisProduct D.n m ^ 2

theorem sourceNormalizationInt_pos (D : PublishedPearsonParameters) (m : ℕ) :
    0 < sourceNormalizationInt D m := by
  unfold sourceNormalizationInt
  have h : (0 : ℚ) < (sourceLCM D.n : ℚ) := by
    exact_mod_cast sourceLCM_pos D.n
  exact mul_pos (pow_pos (pow_pos h _) _) (pow_pos (sourceBasisProduct_pos _ _) _)

theorem sourceNormalizationInt_formula (D : PublishedPearsonParameters) (m : ℕ) :
    sourceNormalizationInt D m =
      (sourceLCM D.n : ℚ) ^ (D.s * m) /
        (∏ i : Fin m, (blockFactorial D.n i.val : ℚ)) ^ 2 := by
  unfold sourceNormalizationInt sourceBasisProduct basisLeading
  rw [Finset.prod_inv_distrib, ← pow_mul, inv_pow, div_eq_mul_inv]

/-- The paper's integer-weight normalization expressed on rational weights. -/
def sourceNormalizationRat (D : PublishedPearsonParameters)
    (W : EliminatingWeights D) (m : ℕ) : ℚ :=
  (kernelWeightDenominator W.weight : ℚ) ^ m * sourceNormalizationInt D m

theorem sourceNormalizationRat_pos (D : PublishedPearsonParameters)
    (W : EliminatingWeights D) (m : ℕ) :
    0 < sourceNormalizationRat D W m := by
  unfold sourceNormalizationRat
  have h : (0 : ℚ) < (kernelWeightDenominator W.weight : ℚ) := by
    exact_mod_cast kernelWeightDenominator_pos W.weight
  exact mul_pos (pow_pos h _) (sourceNormalizationInt_pos D m)

def transformedHankel (D : PublishedPearsonParameters)
    (W : EliminatingWeights D) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  sourceBasisChange D.n m *
    pearsonHankel D (fun b => integerizedKernelWeight W.weight b) m *
      (sourceBasisChange D.n m)ᵀ

def scaledTransformedHankel (D : PublishedPearsonParameters)
    (W : EliminatingWeights D) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  ((sourceLCM D.n : ℝ) ^ D.s) • transformedHankel D W m

/-- Finite change of basis and scalar determinant homogeneity. -/
theorem source_normalization_det_identity (D : PublishedPearsonParameters)
    (W : EliminatingWeights D) (m : ℕ) :
    (scaledTransformedHankel D W m).det =
      (sourceNormalizationInt D m : ℝ) *
        pearsonDeterminant D (fun b => integerizedKernelWeight W.weight b) m := by
  unfold scaledTransformedHankel transformedHankel pearsonDeterminant
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, sourceBasisChange_det]
  unfold sourceNormalizationInt
  push_cast
  ring

/-- No denominator assumption is needed for this finite integral-matrix step. -/
theorem det_is_integer_of_entries {m : ℕ} (H : Matrix (Fin m) (Fin m) ℝ)
    (h : ∀ i j, ∃ z : ℤ, H i j = (z : ℝ)) :
    ∃ z : ℤ, H.det = (z : ℝ) := by
  classical
  let A : Matrix (Fin m) (Fin m) ℤ := fun i j => Classical.choose (h i j)
  have hA : A.map (Int.castRingHom ℝ) = H := by
    ext i j
    exact (Classical.choose_spec (h i j)).symm
  refine ⟨A.det, ?_⟩
  rw [Int.cast_det, hA]

theorem source_integer_normalization_of_entries
    (D : PublishedPearsonParameters) (W : EliminatingWeights D) (m : ℕ)
    (h : ∀ i j, ∃ z : ℤ, scaledTransformedHankel D W m i j = (z : ℝ)) :
    ∃ z : ℤ, (sourceNormalizationInt D m : ℝ) *
      pearsonDeterminant D (fun b => integerizedKernelWeight W.weight b) m =
        (z : ℝ) := by
  rw [← source_normalization_det_identity]
  exact det_is_integer_of_entries _ h

/-- The literature uses integer weights. Its normalization on the rational
comparison determinant is D(v)^m times the integer normalizer. -/
theorem source_normalization_rat_identity
    (D : PublishedPearsonParameters) (W : EliminatingWeights D) (m : ℕ) :
    (sourceNormalizationRat D W m : ℝ) * pearsonDeterminantRat D W.weight m =
      (sourceNormalizationInt D m : ℝ) *
        pearsonDeterminant D (fun b => integerizedKernelWeight W.weight b) m := by
  rw [pearsonDeterminant_integerized_eq_commonDenominator_pow]
  unfold sourceNormalizationRat
  push_cast
  ring

/-- Exact technical linearity/readout bridge, restricted to admissible sizes.
This is not asserted merely from the definition of a tsum. It must be
established using summability of the source progression series. -/
def PearsonPochhammerBasisReadout (D : PublishedPearsonParameters)
    (W : EliminatingWeights D) : Prop :=
  ∀ m, AdmissibleHankelSize D m → ∀ i j : Fin m,
    transformedHankel D W m i j =
      pearsonFunctional D (fun b => integerizedKernelWeight W.weight b)
        (sourceBasis D.n i.val * sourceBasis D.n j.val)

/-- Source Lemma 3.1 restricted to the basis products needed by Proposition 3.2.
Only the entrywise arithmetic lemma remains; no determinant is assumed. -/
def RE_PEARSON_POCHHAMMER_MOMENT_INTEGRALITY
    (D : PublishedPearsonParameters) (W : EliminatingWeights D) : Prop :=
  ∀ m, AdmissibleHankelSize D m → ∀ i j : Fin m,
    ∃ z : ℤ, (sourceLCM D.n : ℝ) ^ D.s *
      pearsonFunctional D (fun b => integerizedKernelWeight W.weight b)
        (sourceBasis D.n i.val * sourceBasis D.n j.val) = (z : ℝ)

/-- Derive the old determinant-level RE input from the local arithmetic
lemma, the finite basis readout, and exact source scale alignment. -/
theorem RE_PEARSON_ARITHMETIC_INTEGRALITY_of_pochhammer
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (S : PearsonDeterminantScale D W)
    (hScale : ∀ m, S.normalizationRat m = sourceNormalizationRat D W m)
    (hRead : PearsonPochhammerBasisReadout D W)
    (hEntry : RE_PEARSON_POCHHAMMER_MOMENT_INTEGRALITY D W) :
    RE_PEARSON_ARITHMETIC_INTEGRALITY D W S := by
  intro m hm
  rw [hScale m, source_normalization_rat_identity]
  apply source_integer_normalization_of_entries
  intro i j
  change ∃ z : ℤ, (sourceLCM D.n : ℝ) ^ D.s *
    transformedHankel D W m i j = (z : ℝ)
  rw [hRead m (S.admissible_subset m hm) i j]
  exact hEntry m (S.admissible_subset m hm) i j

/-- Assembly with a local Pochhammer arithmetic input instead of the
determinant-integrality input. No analytic RE is discharged here. -/
def determinantGatesOfPochhammerRE
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (S : PearsonDeterminantScale D W)
    (hScale : ∀ m, S.normalizationRat m = sourceNormalizationRat D W m)
    (hRead : PearsonPochhammerBasisReadout D W)
    (hEntry : RE_PEARSON_POCHHAMMER_MOMENT_INTEGRALITY D W)
    (hN : RE_PEARSON_NONVANISHING D W S)
    (hA : RE_PEARSON_ANALYTIC_SMALLNESS D W S) :
    PearsonDeterminantGates D W :=
  determinantGatesOfRE D W S hN
    (RE_PEARSON_ARITHMETIC_INTEGRALITY_of_pochhammer D W S hScale hRead hEntry) hA

/-! ## Finite arithmetic at the partial-fraction readout -/

/-- The remaining arithmetic tests concern integer values, not determinants. -/
def HasIntegerValue (x : ℝ) : Prop := ∃ z : ℤ, x = (z : ℝ)

private theorem hasIntegerValue_int (a : ℤ) : HasIntegerValue (a : ℝ) :=
  ⟨a, rfl⟩

private theorem hasIntegerValue_add {x y : ℝ}
    (hx : HasIntegerValue x) (hy : HasIntegerValue y) :
    HasIntegerValue (x + y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, by simp⟩

private theorem hasIntegerValue_mul {x y : ℝ}
    (hx : HasIntegerValue x) (hy : HasIntegerValue y) :
    HasIntegerValue (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a * b, by simp⟩

private theorem hasIntegerValue_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, HasIntegerValue (f i)) :
    HasIntegerValue (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasIntegerValue_add
      (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- The actual integer-weight elimination power sum. -/
def integerPowerSum (D : PublishedPearsonParameters)
    (W : EliminatingWeights D) (k : ℕ) : ℤ :=
  ∑ b : D.PsiB,
    integerizedKernelWeight W.weight b * (b.1 : ℤ) ^ (2 * k + 3)

theorem integerPowerSum_zero (D : PublishedPearsonParameters)
    (W : EliminatingWeights D) (k : ℕ) (hk : k ∈ D.irrationalIndices) :
    integerPowerSum D W k = 0 := by
  exact integerizedKernelWeight_annihilates_int W
    (⟨k, hk⟩ : D.irrationalIndices)

/--
The arithmetic part of the partial-fraction readout, cf. equations
(3.2)--(3.9) in the source. correction b is the sum of the finite
rational Hurwitz-tail corrections on the b-progressions.
The readout is the scaled identity before eliminating irrational terms.
The exact partial fractions, coefficient denominator bounds and
tail-correction denominator bounds are still research inputs.
-/
structure PearsonPartialFractionArithmetic (D : PublishedPearsonParameters)
    (W : EliminatingWeights D) (P : Polynomial ℝ) where
  correction : D.PsiB → ℚ
  coefficient : ℕ → ℚ
  correction_integral : ∀ b : D.PsiB,
    HasIntegerValue ((sourceLCM D.n : ℝ) ^ D.s * (correction b : ℝ))
  coefficient_integral : ∀ k ∈ oddIndicesThrough D.s,
    HasIntegerValue ((sourceLCM D.n : ℝ) ^ D.s * (coefficient k : ℝ))
  scaled_readout :
    (sourceLCM D.n : ℝ) ^ D.s *
        pearsonFunctional D (fun b => integerizedKernelWeight W.weight b) P =
      (D.A0 : ℝ) * (∑ b : D.PsiB,
        (integerizedKernelWeight W.weight b : ℝ) *
          ((sourceLCM D.n : ℝ) ^ D.s * (correction b : ℝ))) +
      ∑ k ∈ oddIndicesThrough D.s,
        (integerPowerSum D W k : ℝ) *
          ((sourceLCM D.n : ℝ) ^ D.s * (coefficient k : ℝ)) *
          ((D.A0 : ℝ) * oddZetaValue k)

/-- Irrational coordinates vanish by the integer kernel identity. The
complementary coordinates are cleared by A0. Only the local coefficient,
tail and readout inputs above are needed to prove moment integrality. -/
theorem partial_fraction_moment_integral
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (P : Polynomial ℝ) (A : PearsonPartialFractionArithmetic D W P) :
    HasIntegerValue ((sourceLCM D.n : ℝ) ^ D.s *
        pearsonFunctional D (fun b => integerizedKernelWeight W.weight b) P) := by
  rw [A.scaled_readout]
  apply hasIntegerValue_add
  · apply hasIntegerValue_mul
    · exact ⟨(D.A0 : ℤ), by simp⟩
    · apply hasIntegerValue_sum
      intro b _
      exact hasIntegerValue_mul
        (hasIntegerValue_int (integerizedKernelWeight W.weight b))
        (A.correction_integral b)
  · apply hasIntegerValue_sum
    intro k hk
    by_cases hI : k ∈ D.irrationalIndices
    · rw [integerPowerSum_zero D W k hI]
      simp [HasIntegerValue]
    · exact hasIntegerValue_mul
        (hasIntegerValue_mul (hasIntegerValue_int (integerPowerSum D W k))
          (A.coefficient_integral k hk))
        (D.rational_values_common_denominator k hk hI)

/-- Local partial-fraction data for precisely the basis products needed
in the source determinant argument. -/
def RE_PEARSON_PARTIAL_FRACTION_ARITHMETIC
    (D : PublishedPearsonParameters) (W : EliminatingWeights D) : Prop :=
  ∀ m, AdmissibleHankelSize D m → ∀ i j : Fin m,
    Nonempty (PearsonPartialFractionArithmetic D W
      (sourceBasis D.n i.val * sourceBasis D.n j.val))

theorem pochhammer_moment_integrality_of_partial_fraction
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (h : RE_PEARSON_PARTIAL_FRACTION_ARITHMETIC D W) :
    RE_PEARSON_POCHHAMMER_MOMENT_INTEGRALITY D W := by
  intro m hm i j
  obtain ⟨A⟩ := h m hm i j
  exact partial_fraction_moment_integral D W _ A

theorem RE_PEARSON_ARITHMETIC_INTEGRALITY_of_partial_fraction
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (S : PearsonDeterminantScale D W)
    (hScale : ∀ m, S.normalizationRat m = sourceNormalizationRat D W m)
    (hRead : PearsonPochhammerBasisReadout D W)
    (hPF : RE_PEARSON_PARTIAL_FRACTION_ARITHMETIC D W) :
    RE_PEARSON_ARITHMETIC_INTEGRALITY D W S :=
  RE_PEARSON_ARITHMETIC_INTEGRALITY_of_pochhammer D W S hScale hRead
    (pochhammer_moment_integrality_of_partial_fraction D W hPF)

end ZetaOdd.PearsonPochhammer
