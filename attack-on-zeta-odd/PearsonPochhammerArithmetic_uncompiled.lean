import OddZetaResearchInputs_uncompiled

/-!
# TRANS_62 — Pearson Pochhammer arithmetic normalization [UNCOMPILED]

Source: Fischler–Lai–Sprang–Zudilin, arXiv:2611.16156v1,
Lemma 3.1 and Proposition 3.2.

The integer-weight normalization is d_n^(s*m)/(prod_i f_(n,i))^2,
where d_n=lcm(1,...,n) and f_(n,i)=n!^(i/n)*(i%n)!.
The determinant algebra is internal. The transformed-Hankel readout is
now derived from the existing absolute-convergence input (TRANS_63).
The source moment integrality remains an explicit arithmetic obligation.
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
      (sourceBasisChange D.n m).transpose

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
  rw [Int.cast_det]
  exact congrArg Matrix.det hA.symm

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

/-! ## TRANS_63 — finite-basis linearity from absolute convergence -/

/-- Summand of one arithmetic progression, before the outer finite weights. -/
private def progressionTerm (D : PublishedPearsonParameters)
    (P : Polynomial ℝ) (b j ν : ℕ) : ℝ :=
  Rn D ((ν : ℝ) + (j : ℝ) / (b : ℝ)) *
    symmetrizedPolynomialValue D P ((ν : ℝ) + (j : ℝ) / (b : ℝ))

private def progressionBlock (D : PublishedPearsonParameters)
    (P : Polynomial ℝ) (b : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 b, ∑' ν : ℕ, progressionTerm D P b j ν

/-- Each summand is linear in the polynomial, without a convergence premise. -/
private theorem progressionTerm_finset_combination {ι : Type*}
    (D : PublishedPearsonParameters) (s : Finset ι)
    (c : ι → ℝ) (P : ι → Polynomial ℝ) (b j ν : ℕ) :
    progressionTerm D (∑ i ∈ s, C (c i) * P i) b j ν =
      ∑ i ∈ s, c i * progressionTerm D (P i) b j ν := by
  unfold progressionTerm symmetrizedPolynomialValue
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The absolutely convergent monomial series permit finite combinations
to be interchanged with the infinite progression sum. -/
private theorem progression_tsum_finset_combination {ι : Type*}
    (D : PublishedPearsonParameters) (w : D.PsiB → ℤ)
    (A : PearsonSeriesConvergence D w)
    (s : Finset ι) (c : ι → ℝ) (P : ι → Polynomial ℝ)
    (hP : ∀ i ∈ s, NAdmissible D (P i))
    (b : ℕ) (hb : b ∈ D.PsiB) (j : ℕ) (hj : j ∈ Finset.Icc 1 b) :
    (∑' ν : ℕ, progressionTerm D (∑ i ∈ s, C (c i) * P i) b j ν) =
      ∑ i ∈ s, c i * (∑' ν : ℕ, progressionTerm D (P i) b j ν) := by
  have hs : ∀ i ∈ s, Summable (fun ν : ℕ => progressionTerm D (P i) b j ν) := by
    intro i hi
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, progressionTerm] using
      A.summable (P i) (hP i hi) b hb j hj
  calc
    _ = ∑' ν : ℕ, ∑ i ∈ s, c i * progressionTerm D (P i) b j ν := by
      apply tsum_congr
      intro ν
      exact progressionTerm_finset_combination D s c P b j ν
    _ = ∑ i ∈ s, ∑' ν : ℕ, c i * progressionTerm D (P i) b j ν :=
      Summable.tsum_finsetSum (fun i hi => (hs i hi).mul_left (c i))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (hs i hi).tsum_mul_left (c i)

private theorem progressionBlock_finset_combination {ι : Type*}
    (D : PublishedPearsonParameters) (w : D.PsiB → ℤ)
    (A : PearsonSeriesConvergence D w)
    (s : Finset ι) (c : ι → ℝ) (P : ι → Polynomial ℝ)
    (hP : ∀ i ∈ s, NAdmissible D (P i))
    (b : ℕ) (hb : b ∈ D.PsiB) :
    progressionBlock D (∑ i ∈ s, C (c i) * P i) b =
      ∑ i ∈ s, c i * progressionBlock D (P i) b := by
  unfold progressionBlock
  calc
    _ = ∑ j ∈ Finset.Icc 1 b, ∑ i ∈ s,
          c i * (∑' ν : ℕ, progressionTerm D (P i) b j ν) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact progression_tsum_finset_combination D w A s c P hP b hb j hj
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

private theorem weighted_finite_sum_swap {α β : Type*}
    (s : Finset α) (t : Finset β) (w : α → ℝ) (c : β → ℝ)
    (f : α → β → ℝ) :
    (∑ a ∈ s, w a * (∑ b ∈ t, c b * f a b)) =
      ∑ b ∈ t, c b * (∑ a ∈ s, w a * f a b) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- Exact finite linearity of the actual weighted progression functional.
Only the constituent polynomials need to satisfy the degree condition. -/
theorem pearsonFunctional_finset_combination {ι : Type*}
    (D : PublishedPearsonParameters) (w : D.PsiB → ℤ)
    (A : PearsonSeriesConvergence D w)
    (s : Finset ι) (c : ι → ℝ) (P : ι → Polynomial ℝ)
    (hP : ∀ i ∈ s, NAdmissible D (P i)) :
    pearsonFunctional D w (∑ i ∈ s, C (c i) * P i) =
      ∑ i ∈ s, c i * pearsonFunctional D w (P i) := by
  classical
  change (D.A0 : ℝ) * (∑ b : D.PsiB,
      (w b : ℝ) * progressionBlock D (∑ i ∈ s, C (c i) * P i) b.val) =
    ∑ i ∈ s, c i * ((D.A0 : ℝ) * (∑ b : D.PsiB,
      (w b : ℝ) * progressionBlock D (P i) b.val))
  calc
    _ = (D.A0 : ℝ) * (∑ b : D.PsiB, (w b : ℝ) *
          (∑ i ∈ s, c i * progressionBlock D (P i) b.val)) := by
      apply congrArg ((D.A0 : ℝ) * ·)
      apply Finset.sum_congr rfl
      intro b hb
      rw [progressionBlock_finset_combination D w A s c P hP b.val b.property]
    _ = (D.A0 : ℝ) * (∑ i ∈ s, c i *
          (∑ b : D.PsiB, (w b : ℝ) * progressionBlock D (P i) b.val)) := by
      apply congrArg ((D.A0 : ℝ) * ·)
      exact weighted_finite_sum_swap Finset.univ s
        (fun b : D.PsiB => (w b : ℝ)) c
        (fun b i => progressionBlock D (P i) b.val)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem sourceBasis_degree_le (n i : ℕ) :
    (sourceBasis n i).natDegree ≤ i := by
  unfold sourceBasis
  calc
    _ ≤ (C (basisLeading n i : ℝ)).natDegree + (risingPoly i).natDegree :=
      Polynomial.natDegree_mul_le
    _ = i := by rw [Polynomial.natDegree_C, risingPoly_degree, zero_add]

theorem sourceBasis_expansion (n m : ℕ) (i : Fin m) :
    sourceBasis n i.val =
      ∑ a : Fin m, C (sourceBasisChange n m i a) * X ^ a.val := by
  have hlt : (sourceBasis n i.val).natDegree < m :=
    lt_of_le_of_lt (sourceBasis_degree_le n i.val) i.isLt
  calc
    _ = ∑ a ∈ Finset.range m,
        C ((sourceBasis n i.val).coeff a) * X ^ a :=
      (sourceBasis n i.val).as_sum_range_C_mul_X_pow' hlt
    _ = _ := by
      exact (Fin.sum_univ_eq_sum_range
        (fun a : ℕ => C ((sourceBasis n i.val).coeff a) * X ^ a) m).symm

theorem sourceBasis_product_expansion (n m : ℕ) (i j : Fin m) :
    sourceBasis n i.val * sourceBasis n j.val =
      ∑ ab : Fin m × Fin m,
        C (sourceBasisChange n m i ab.1 * sourceBasisChange n m j ab.2) *
          X ^ (ab.1.val + ab.2.val) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = (∑ a : Fin m, C (sourceBasisChange n m i a) * X ^ a.val) *
        (∑ b : Fin m, C (sourceBasisChange n m j b) * X ^ b.val) :=
      congrArg₂ (· * ·) (sourceBasis_expansion n m i) (sourceBasis_expansion n m j)
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [map_mul, pow_add]
      ring

/-- The maximal exponent a+b in the m-by-m Hankel matrix is 2m-2. -/
theorem hankel_monomial_admissible (D : PublishedPearsonParameters)
    (m : ℕ) (hm : AdmissibleHankelSize D m) (a b : Fin m) :
    NAdmissible D ((X : Polynomial ℝ) ^ (a.val + b.val)) := by
  unfold NAdmissible
  rw [Polynomial.natDegree_X_pow]
  have ha := a.isLt
  have hb := b.isLt
  have hbound := hm.2
  omega

/-- TRANS_63: the matrix readout is a consequence of the existing
absolute-convergence input. No independent readout hypothesis is needed. -/
theorem pearsonPochhammerBasisReadout_of_convergence
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (hConv : RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE D W) :
    PearsonPochhammerBasisReadout D W := by
  classical
  obtain ⟨A⟩ := hConv
  intro m hm i j
  let w : D.PsiB → ℤ := fun b => integerizedKernelWeight W.weight b
  have hlin := pearsonFunctional_finset_combination D w A
    (Finset.univ : Finset (Fin m × Fin m))
    (fun ab => sourceBasisChange D.n m i ab.1 * sourceBasisChange D.n m j ab.2)
    (fun ab => (X : Polynomial ℝ) ^ (ab.1.val + ab.2.val))
    (fun ab _ => hankel_monomial_admissible D m hm ab.1 ab.2)
  change transformedHankel D W m i j =
    pearsonFunctional D w (sourceBasis D.n i.val * sourceBasis D.n j.val)
  rw [sourceBasis_product_expansion, hlin, Fintype.sum_prod_type]
  unfold transformedHankel
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pearsonHankel]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  dsimp only [w]
  ring

/-- Actual normalized moment determinant, under the existing series
convergence input alone. -/
theorem source_normalized_moment_det_identity
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (hConv : RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE D W)
    (m : ℕ) (hm : AdmissibleHankelSize D m) :
    (sourceNormalizationInt D m : ℝ) *
        pearsonDeterminant D (fun b => integerizedKernelWeight W.weight b) m =
      (show Matrix (Fin m) (Fin m) ℝ from
        fun i j => (sourceLCM D.n : ℝ) ^ D.s *
          pearsonFunctional D (fun b => integerizedKernelWeight W.weight b)
            (sourceBasis D.n i.val * sourceBasis D.n j.val)).det := by
  rw [← source_normalization_det_identity]
  apply congrArg Matrix.det
  ext i j
  change (sourceLCM D.n : ℝ) ^ D.s * transformedHankel D W m i j = _
  rw [pearsonPochhammerBasisReadout_of_convergence D W hConv m hm i j]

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
      exact ⟨0, by simp⟩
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


/-! ## Source-aligned arithmetic assembly without a readout field -/

/-- The remaining size selection data do not choose a normalization. -/
structure PearsonSourceSizeSelection (D : PublishedPearsonParameters) where
  admissible : ℕ → Prop
  admissible_subset : ∀ m, admissible m → AdmissibleHankelSize D m
  analytic_range : ∀ m, admissible m →
    2 * (m : ℝ) ≤ ((D.s : ℝ) - D.B ^ 2 - 10) * (D.n : ℝ)

/-- The rational-weight normalizer is fixed by the integer-weight source
normalizer and the common denominator. It is not a research parameter. -/
def sourceAlignedDeterminantScale
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (T : PearsonSourceSizeSelection D) : PearsonDeterminantScale D W where
  admissible := T.admissible
  admissible_subset := T.admissible_subset
  analytic_range := T.analytic_range
  normalizationRat := sourceNormalizationRat D W
  normalizationRat_pos := sourceNormalizationRat_pos D W

/-- The arithmetic determinant input is derived from the local arithmetic
RE and existing convergence, with the normalization fixed definitionally. -/
theorem source_aligned_arithmetic_integrality
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (T : PearsonSourceSizeSelection D)
    (hConv : RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE D W)
    (hPF : RE_PEARSON_PARTIAL_FRACTION_ARITHMETIC D W) :
    RE_PEARSON_ARITHMETIC_INTEGRALITY D W
      (sourceAlignedDeterminantScale D W T) :=
  RE_PEARSON_ARITHMETIC_INTEGRALITY_of_partial_fraction
    D W (sourceAlignedDeterminantScale D W T) (fun _ => rfl)
    (pearsonPochhammerBasisReadout_of_convergence D W hConv) hPF

/-- The strengthened receiver removes determinant integrality, basis
readout and normalizer alignment from the independent input list.
The remaining local partial-fraction arithmetic and analytic REs are
explicit and still need source-specific proofs. -/
structure PearsonPochhammerResearchInstance (D : PublishedPearsonParameters) where
  series_convergence : ∀ W : EliminatingWeights D,
    RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE D W
  sizes : ∀ W : EliminatingWeights D, PearsonSourceSizeSelection D
  partial_fraction : ∀ W : EliminatingWeights D,
    RE_PEARSON_PARTIAL_FRACTION_ARITHMETIC D W
  nonvanishing : ∀ W : EliminatingWeights D,
    RE_PEARSON_NONVANISHING D W (sourceAlignedDeterminantScale D W (sizes W))
  analytic_smallness : ∀ W : EliminatingWeights D,
    RE_PEARSON_ANALYTIC_SMALLNESS D W (sourceAlignedDeterminantScale D W (sizes W))

def PearsonPochhammerResearchInstance.toResearchInstance
    {D : PublishedPearsonParameters} (R : PearsonPochhammerResearchInstance D) :
    PearsonResearchInstance D where
  series_convergence := R.series_convergence
  scale := fun W => sourceAlignedDeterminantScale D W (R.sizes W)
  nonvanishing := R.nonvanishing
  arithmetic_integrality := fun W =>
    source_aligned_arithmetic_integrality D W (R.sizes W)
      (R.series_convergence W) (R.partial_fraction W)
  analytic_smallness := R.analytic_smallness

theorem conditional_count_of_pochhammer
    (D : PublishedPearsonParameters) (R : PearsonPochhammerResearchInstance D) :
    D.PsiB.card ≤ D.irrationalIndices.card :=
  conditional_count_at_parameter D R.toResearchInstance

/-- Cofinal receiver with the localized partial-fraction RE in place of
the determinant-integrality RE. This is a fixed-parameter abstraction,
not a proof of the literature's sufficiently-large-n parameter selection. -/
structure OddZetaPochhammerResearchProgram where
  family : PearsonParameterFamily
  instanceFor : ∀ (s : ℕ) (hs : family.threshold < s) (ho : s % 2 = 1),
    PearsonPochhammerResearchInstance (family.parameters s hs ho)

def OddZetaPochhammerResearchProgram.toResearchProgram
    (R : OddZetaPochhammerResearchProgram) : OddZetaPearsonResearchProgram where
  family := R.family
  instanceFor := fun s hs ho => (R.instanceFor s hs ho).toResearchInstance

theorem ODD_ZETA_POCHHAMMER_RE_CONDITIONAL_CLOSURE
    (R : OddZetaPochhammerResearchProgram) :
    ∀ M : ℕ, ∃ s : ℕ, ∃ hs : R.family.threshold < s,
      ∃ ho : s % 2 = 1,
        M ≤ (R.family.parameters s hs ho).irrationalIndices.card :=
  ODD_ZETA_PEARSON_RE_IRRATIONALITY_CLOSURE R.toResearchProgram


/-! ## TRANS_64 — reflection and finite pole-order cancellation

These are exact algebraic identities for the actual Pearson summand and
finite partial fractions. Existence of the source partial-fraction
coefficients and their denominator estimates are not assumed as proved.
The finite-cutoff formula deliberately handles order one before any
infinite sums are taken.
-/

namespace PoleArithmetic

/-- Reflection of a rising factorial, including the empty product. -/
theorem rising_reflection (x : ℝ) (m : ℕ) :
    rising (-x - (m : ℝ) + 1) m = (-1 : ℝ) ^ m * rising x m := by
  cases m with
  | zero => simp [rising]
  | succ m =>
    unfold rising
    simp only [← Fin.prod_univ_eq_prod_range]
    calc
      _ = ∏ j : Fin (m + 1), (-1 : ℝ) * (x + (j.rev.val : ℝ)) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hrev : (j.val : ℝ) + (j.rev.val : ℝ) = (m : ℝ) := by
          exact_mod_cast Fin.add_rev_cast j
        push_cast
        linarith
      _ = (-1 : ℝ) ^ (m + 1) *
          (∏ j : Fin (m + 1), (x + (j.val : ℝ))) := by
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        exact Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
          (fun j : Fin (m + 1) => x + (j.val : ℝ))

private theorem even_n (D : PublishedPearsonParameters) : Even D.n :=
  Nat.even_iff.mpr D.n_even

private theorem odd_s (D : PublishedPearsonParameters) : Odd D.s :=
  Nat.odd_iff.mpr D.s_odd

private theorem odd_n_succ (D : PublishedPearsonParameters) : Odd (D.n + 1) := by
  apply Nat.odd_iff.mpr
  have hn := D.n_even
  omega

/-- The parameter set of numerator shifts is invariant under theta ↦ 1-theta. -/
private theorem numerator_product_reflection
    (D : PublishedPearsonParameters) (t : ℝ) :
    (∏ θ ∈ D.ZB, rising ((-t - (D.n : ℝ)) + (θ : ℝ)) D.n) =
      ∏ θ ∈ D.ZB, rising (t + (θ : ℝ)) D.n := by
  classical
  calc
    _ = ∏ θ ∈ D.ZB, rising (t + ((1 - θ : ℚ) : ℝ)) D.n := by
      apply Finset.prod_congr rfl
      intro θ hθ
      calc
        _ = rising (-(t + ((1 - θ : ℚ) : ℝ)) - (D.n : ℝ) + 1) D.n := by
          apply congrArg (fun x : ℝ => rising x D.n)
          push_cast
          ring
        _ = _ := by
          rw [rising_reflection, (even_n D).neg_one_pow, one_mul]
    _ = _ := by
      refine Finset.prod_bij (fun θ _ => 1 - θ) ?_ ?_ ?_ ?_
      · intro θ hθ
        exact D.ZB_reflection θ hθ
      · intro a ha b hb hab
        linarith
      · intro θ hθ
        refine ⟨1 - θ, D.ZB_reflection θ hθ, ?_⟩
        ring
      · intro θ hθ
        rfl

/-- The denominator has odd reflection sign since n is even. -/
private theorem denominator_rising_reflection
    (D : PublishedPearsonParameters) (t : ℝ) :
    rising (-t - (D.n : ℝ)) (D.n + 1) =
      -rising t (D.n + 1) := by
  calc
    _ = rising (-t - ((D.n + 1 : ℕ) : ℝ) + 1) (D.n + 1) := by
      apply congrArg (fun x : ℝ => rising x (D.n + 1))
      push_cast
      ring
    _ = _ := by
      rw [rising_reflection, (odd_n_succ D).neg_one_pow, neg_one_mul]

/-- Reflection for the actual rational function R_n. This identity is
also valid at poles in Lean's totalized division convention. -/
theorem Rn_reflection (D : PublishedPearsonParameters) (t : ℝ) :
    Rn D (-t - (D.n : ℝ)) = -Rn D t := by
  unfold Rn
  rw [numerator_product_reflection, denominator_rising_reflection,
    (odd_s D).neg_pow, div_neg]

/-- The symmetrized polynomial factor is invariant under reflection. -/
theorem symmetrizedPolynomialValue_reflection
    (D : PublishedPearsonParameters) (P : Polynomial ℝ) (t : ℝ) :
    symmetrizedPolynomialValue D P (-t - (D.n : ℝ)) =
      symmetrizedPolynomialValue D P t := by
  unfold symmetrizedPolynomialValue
  have h₁ : -t - (D.n : ℝ) + (D.n : ℝ) / 2 =
      -t - (D.n : ℝ) / 2 := by ring
  have h₂ : -(-t - (D.n : ℝ)) - (D.n : ℝ) / 2 =
      t + (D.n : ℝ) / 2 := by ring
  rw [h₁, h₂, add_comm]

/-- The actual summand Q_{n,P}, not an abstract moment sequence. -/
def sourceQ (D : PublishedPearsonParameters) (P : Polynomial ℝ) (t : ℝ) : ℝ :=
  Rn D t * symmetrizedPolynomialValue D P t

theorem sourceQ_reflection (D : PublishedPearsonParameters)
    (P : Polynomial ℝ) (t : ℝ) :
    sourceQ D P (-t - (D.n : ℝ)) = -sourceQ D P t := by
  unfold sourceQ
  rw [Rn_reflection, symmetrizedPolynomialValue_reflection, neg_mul]

/-- A finite partial-fraction array. Order r is indexed by a natural
number and the sum uses exactly 1 ≤ r ≤ s. -/
abbrev PoleArray (n : ℕ) := ℕ → Fin (n + 1) → ℝ

def poleTotal {n : ℕ} (a : PoleArray n) (r : ℕ) : ℝ :=
  ∑ h : Fin (n + 1), a r h

def poleExpansion {n : ℕ} (s : ℕ) (a : PoleArray n) (t : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 s, ∑ h : Fin (n + 1), a r h / (t + (h.val : ℝ)) ^ r

/-- Reflecting the partial fractions reindexes h and contributes (-1)^r. -/
theorem poleExpansion_reflection {n : ℕ} (s : ℕ) (a : PoleArray n) (t : ℝ) :
    poleExpansion s a (-t - (n : ℝ)) =
      poleExpansion s (fun r h => (-1 : ℝ) ^ r * a r h.rev) t := by
  unfold poleExpansion
  apply Finset.sum_congr rfl
  intro r hr
  calc
    _ = ∑ h : Fin (n + 1),
          a r h.rev / (-t - (n : ℝ) + (h.rev.val : ℝ)) ^ r := by
      exact (Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n + 1)))
        (fun h : Fin (n + 1) => a r h / (-t - (n : ℝ) + (h.val : ℝ)) ^ r)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h hh
      have hrev : (h.val : ℝ) + (h.rev.val : ℝ) = (n : ℝ) := by
        exact_mod_cast Fin.add_rev_cast h
      have harg : -t - (n : ℝ) + (h.rev.val : ℝ) =
          -(t + (h.val : ℝ)) := by linarith
      rw [harg]
      dsimp only
      rcases Nat.even_or_odd r with he | ho
      · rw [he.neg_pow, he.neg_one_pow, one_mul]
      · rw [ho.neg_pow, ho.neg_one_pow, div_neg, neg_one_mul, neg_div]

/-- Reflection-compatible coefficients can be selected without a separate
uniqueness theorem for partial fractions. The rational version is the
same formula over Q. -/
def antisymmetrizedCoefficients {n : ℕ} (a : PoleArray n) : PoleArray n :=
  fun r h => (a r h - (-1 : ℝ) ^ r * a r h.rev) / 2

theorem antisymmetrizedCoefficients_reflection {n : ℕ}
    (a : PoleArray n) (r : ℕ) (h : Fin (n + 1)) :
    antisymmetrizedCoefficients a r h.rev =
      -((-1 : ℝ) ^ r) * antisymmetrizedCoefficients a r h := by
  unfold antisymmetrizedCoefficients
  rw [Fin.rev_rev]
  rcases Nat.even_or_odd r with he | ho
  · rw [he.neg_one_pow]
    ring
  · rw [ho.neg_one_pow]
    ring

/-- The total coefficient at every even pole order is zero. -/
theorem even_poleTotal_zero {n : ℕ} (a : PoleArray n)
    (r : ℕ) (he : Even r)
    (hRef : ∀ h : Fin (n + 1), a r h.rev = -a r h) :
    poleTotal a r = 0 := by
  unfold poleTotal
  have hsum : (∑ h : Fin (n + 1), a r h.rev) =
      ∑ h : Fin (n + 1), a r h :=
    Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin (n + 1))) (a r)
  have hneg : (∑ h : Fin (n + 1), a r h.rev) =
      -(∑ h : Fin (n + 1), a r h) := by
    simp_rw [hRef]
    rw [Finset.sum_neg_distrib]
  linarith

theorem antisymmetrized_even_poleTotal_zero {n : ℕ}
    (a : PoleArray n) (r : ℕ) (he : Even r) :
    poleTotal (antisymmetrizedCoefficients a) r = 0 := by
  apply even_poleTotal_zero _ r he
  intro h
  rw [antisymmetrizedCoefficients_reflection, he.neg_one_pow, neg_one_mul]

/-- Each antisymmetrized array represents half the difference of the
original and reflected rational expansions. -/
theorem poleExpansion_antisymmetrized {n : ℕ}
    (s : ℕ) (a : PoleArray n) (t : ℝ) :
    poleExpansion s (antisymmetrizedCoefficients a) t =
      (poleExpansion s a t - poleExpansion s a (-t - (n : ℝ))) / 2 := by
  rw [poleExpansion_reflection]
  unfold poleExpansion antisymmetrizedCoefficients
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h hh
  ring

/-- Reflection-compatible partial fractions of Q on any reflection-stable
nonpole domain where an original partial fraction identity is available. -/
theorem sourceQ_of_antisymmetrized_expansion
    (D : PublishedPearsonParameters) (P : Polynomial ℝ)
    (a : PoleArray D.n) (t : ℝ)
    (h₁ : poleExpansion D.s a t = sourceQ D P t)
    (h₂ : poleExpansion D.s a (-t - (D.n : ℝ)) =
      sourceQ D P (-t - (D.n : ℝ))) :
    poleExpansion D.s (antisymmetrizedCoefficients a) t = sourceQ D P t := by
  rw [poleExpansion_antisymmetrized, h₁, h₂, sourceQ_reflection]
  ring

/-- Exact finite shift identity. In particular it applies at order one,
where the two separate infinite harmonic sums would not exist. -/
theorem finite_shift_sum (f : ℕ → ℝ) (N h : ℕ) :
    (∑ ν ∈ Finset.range N, f (ν + h)) =
      (∑ ν ∈ Finset.range N, f ν) -
        (∑ ℓ ∈ Finset.range h, f ℓ) +
        (∑ ℓ ∈ Finset.range h, f (N + ℓ)) := by
  have h₁ := Finset.sum_range_add f N h
  have h₂ := Finset.sum_range_add f h N
  rw [Nat.add_comm h N] at h₂
  have hshift : (∑ ν ∈ Finset.range N, f (h + ν)) =
      ∑ ν ∈ Finset.range N, f (ν + h) := by
    apply Finset.sum_congr rfl
    intro ν hν
    rw [Nat.add_comm h ν]
  rw [hshift] at h₂
  linarith only [h₁, h₂]

def baseCutoff (r N : ℕ) (x : ℝ) : ℝ :=
  ∑ ν ∈ Finset.range N, 1 / ((ν : ℝ) + x) ^ r

def finiteHead (r h : ℕ) (x : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range h, 1 / ((ℓ : ℝ) + x) ^ r

def finiteEnd (r N h : ℕ) (x : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range h, 1 / ((N : ℝ) + (ℓ : ℝ) + x) ^ r

/-- Pole shifts contribute a finite head correction and a moving endpoint. -/
theorem pole_shift_cutoff (r N h : ℕ) (x : ℝ) :
    (∑ ν ∈ Finset.range N, 1 / ((ν : ℝ) + x + (h : ℝ)) ^ r) =
      baseCutoff r N x - finiteHead r h x + finiteEnd r N h x := by
  have hs := finite_shift_sum (fun ν : ℕ => 1 / ((ν : ℝ) + x) ^ r) N h
  simpa only [baseCutoff, finiteHead, finiteEnd, Nat.cast_add,
    add_right_comm] using hs

def headCorrection {n : ℕ} (s : ℕ) (a : PoleArray n) (x : ℝ) : ℝ :=
  -∑ r ∈ Finset.Icc 1 s, ∑ h : Fin (n + 1),
    a r h * finiteHead r h.val x

def endCorrection {n : ℕ} (s : ℕ) (a : PoleArray n) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc 1 s, ∑ h : Fin (n + 1),
    a r h * finiteEnd r N h.val x

/-- Sum each pole order at a fixed cutoff, before any use of convergence. -/
theorem single_order_cutoff {n : ℕ} (a : PoleArray n) (r N : ℕ) (x : ℝ) :
    (∑ ν ∈ Finset.range N, ∑ h : Fin (n + 1),
      a r h / ((ν : ℝ) + x + (h.val : ℝ)) ^ r) =
      poleTotal a r * baseCutoff r N x -
        (∑ h : Fin (n + 1), a r h * finiteHead r h.val x) +
        (∑ h : Fin (n + 1), a r h * finiteEnd r N h.val x) := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ h : Fin (n + 1), a r h *
        (∑ ν ∈ Finset.range N, 1 / ((ν : ℝ) + x + (h.val : ℝ)) ^ r) := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν hν
      rw [div_eq_mul_inv, one_div]
    _ = _ := by
      simp_rw [pole_shift_cutoff, mul_add, mul_sub]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      unfold poleTotal
      rw [Finset.sum_mul]

/-- Exact finite progression formula for the complete partial fractions.
It includes r=1 without ever assigning a value to the harmonic series. -/
theorem complete_pole_cutoff {n : ℕ}
    (s : ℕ) (a : PoleArray n) (N : ℕ) (x : ℝ) :
    (∑ ν ∈ Finset.range N, poleExpansion s a ((ν : ℝ) + x)) =
      (∑ r ∈ Finset.Icc 1 s, poleTotal a r * baseCutoff r N x) +
        headCorrection s a x + endCorrection s a N x := by
  unfold poleExpansion
  rw [Finset.sum_comm]
  simp_rw [single_order_cutoff]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  unfold headCorrection endCorrection
  ring

/-- Only odd orders >= 3 survive in the main term if the simple-pole
total vanishes and reflection gives the even-order cancellations. -/
theorem main_orders_filter {n : ℕ}
    (s : ℕ) (a : PoleArray n) (N : ℕ) (x : ℝ)
    (hOne : poleTotal a 1 = 0)
    (hEven : ∀ r : ℕ, Even r → poleTotal a r = 0) :
    (∑ r ∈ Finset.Icc 1 s, poleTotal a r * baseCutoff r N x) =
      ∑ r ∈ (Finset.Icc 1 s).filter (fun r => 3 ≤ r ∧ r % 2 = 1),
        poleTotal a r * baseCutoff r N x := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases hgood : 3 ≤ r ∧ r % 2 = 1
  · rw [if_pos hgood]
  · rw [if_neg hgood]
    have hpos := (Finset.mem_Icc.mp hr).1
    have hbad : r = 1 ∨ Even r := by
      by_cases he : r % 2 = 0
      · exact Or.inr (Nat.even_iff.mpr he)
      · left
        omega
    rcases hbad with rfl | he
    · rw [hOne, zero_mul]
    · rw [hEven r he, zero_mul]

/-- The finite odd-pole cutoff, ready for the convergent Hurwitz readout.
The actual simple-pole total must still be shown zero from the source
decay at infinity; it is not inferred from reflection. -/
theorem odd_pole_cutoff {n : ℕ}
    (s : ℕ) (a : PoleArray n) (N : ℕ) (x : ℝ)
    (hOne : poleTotal (antisymmetrizedCoefficients a) 1 = 0) :
    (∑ ν ∈ Finset.range N,
      poleExpansion s (antisymmetrizedCoefficients a) ((ν : ℝ) + x)) =
      (∑ r ∈ (Finset.Icc 1 s).filter (fun r => 3 ≤ r ∧ r % 2 = 1),
        poleTotal (antisymmetrizedCoefficients a) r * baseCutoff r N x) +
      headCorrection s (antisymmetrizedCoefficients a) x +
      endCorrection s (antisymmetrizedCoefficients a) N x := by
  rw [complete_pole_cutoff, main_orders_filter s _ N x hOne
    (fun r he => antisymmetrized_even_poleTotal_zero a r he)]


/-! ### First-order asymptotics and the actual convergent readout -/

open Filter Topology

private theorem shifted_nat_tendsto_atTop (c d : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) + c + d) atTop atTop := by
  apply tendsto_atTop_add_const_right
  apply tendsto_atTop_add_const_right
  exact tendsto_natCast_atTop_atTop

/-- At first order only the r=1 pole term has a nonzero limit. -/
theorem scaled_pole_term_tendsto (a : ℝ) (h r : ℕ) (hr : 0 < r) :
    Tendsto (fun N : ℕ =>
      ((N : ℝ) + 1) * (a / ((N : ℝ) + 1 + (h : ℝ)) ^ r))
      atTop (𝓝 (if r = 1 then a else 0)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, r = k + 1 := ⟨r - 1, by omega⟩
  subst r
  let u : ℕ → ℝ := fun N => (N : ℝ) + 1 + (h : ℝ)
  let g : ℕ → ℝ := fun N => (u N)⁻¹
  have hg : Tendsto g atTop (𝓝 (0 : ℝ)) :=
    (shifted_nat_tendsto_atTop 1 (h : ℝ)).inv_tendsto_atTop
  have hc : Tendsto (fun _ : ℕ => (h : ℝ)) atTop (𝓝 (h : ℝ)) :=
    tendsto_const_nhds
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have ha : Tendsto (fun _ : ℕ => a) atTop (𝓝 a) :=
    tendsto_const_nhds
  have hratio : Tendsto (fun N => 1 - (h : ℝ) * g N) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using hone.sub (hc.mul hg)
  have hfun : (fun N : ℕ =>
      ((N : ℝ) + 1) * (a / ((N : ℝ) + 1 + (h : ℝ)) ^ (k + 1))) =
      fun N => a * (1 - (h : ℝ) * g N) * (g N)^k := by
    funext N
    have hu : u N ≠ 0 := by dsimp [u]; positivity
    have hunit : ((N : ℝ) + 1) * g N = 1 - (h : ℝ) * g N := by
      change ((N : ℝ) + 1) * (u N)⁻¹ = 1 - (h : ℝ) * (u N)⁻¹
      calc
        _ = (u N - (h : ℝ)) * (u N)⁻¹ := by
          congr 1
          dsimp [u]
          ring
        _ = _ := by rw [sub_mul, mul_inv_cancel₀ hu]
    change ((N : ℝ) + 1) * (a / (u N)^(k+1)) = _
    calc
      _ = a * (((N : ℝ) + 1) * g N) * (g N)^k := by
        dsimp only [g]
        rw [div_eq_mul_inv, ← inv_pow, pow_succ]
        ring
      _ = _ := by rw [hunit]
  rw [hfun]
  have hlim := (ha.mul hratio).mul (hg.pow k)
  cases k with
  | zero => simpa using hlim
  | succ k => simpa using hlim

/-- The first-order limit of the complete finite expansion is exactly
the sum of its simple-pole coefficients. -/
theorem scaled_poleExpansion_tendsto {n : ℕ} (s : ℕ)
    (a : PoleArray n) (hs : 1 ≤ s) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) *
      poleExpansion s a ((N : ℝ) + 1)) atTop (𝓝 (poleTotal a 1)) := by
  classical
  have hlim :
      Tendsto (fun N : ℕ => ∑ r ∈ Finset.Icc 1 s,
        ∑ h : Fin (n + 1), ((N : ℝ) + 1) *
          (a r h / ((N : ℝ) + 1 + (h.val : ℝ)) ^ r))
        atTop (𝓝 (∑ r ∈ Finset.Icc 1 s,
          ∑ h : Fin (n + 1), if r = 1 then a r h else 0)) := by
    apply tendsto_finsetSum
    intro r hr
    apply tendsto_finsetSum
    intro h hh
    exact scaled_pole_term_tendsto (a r h) h.val r (Finset.mem_Icc.mp hr).1
  have htarget :
      (∑ r ∈ Finset.Icc 1 s,
        ∑ h : Fin (n + 1), if r = 1 then a r h else 0) = poleTotal a 1 := by
    calc
      _ = ∑ r ∈ Finset.Icc 1 s, if r = 1 then poleTotal a r else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        by_cases h : r = 1
        · simp [h, poleTotal]
        · simp [h]
      _ = _ := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro r hr hne
          simp [hne]
        · intro hnot
          exact (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hs⟩)).elim
  rw [htarget] at hlim
  simpa only [poleExpansion, Finset.mul_sum] using hlim

theorem simple_poleTotal_zero_of_decay {n : ℕ} (s : ℕ)
    (a : PoleArray n) (hs : 1 ≤ s)
    (hDecay : Tendsto (fun N : ℕ => ((N : ℝ) + 1) *
      poleExpansion s a ((N : ℝ) + 1)) atTop (𝓝 0)) :
    poleTotal a 1 = 0 :=
  tendsto_nhds_unique (scaled_poleExpansion_tendsto s a hs) hDecay

/-- The source decay obligation implies the simple-pole cancellation for
any exact expansion at positive integers. The source degree-to-decay
estimate is kept explicit until it is proved for the concrete R_n. -/
theorem source_simple_poleTotal_zero_of_decay
    (D : PublishedPearsonParameters) (P : Polynomial ℝ)
    (a : PoleArray D.n)
    (hPF : ∀ N : ℕ, poleExpansion D.s a ((N : ℝ) + 1) =
      sourceQ D P ((N : ℝ) + 1))
    (hDecay : Tendsto (fun N : ℕ => ((N : ℝ) + 1) *
      sourceQ D P ((N : ℝ) + 1)) atTop (𝓝 0)) :
    poleTotal a 1 = 0 := by
  apply simple_poleTotal_zero_of_decay D.s a (by have := D.s_large; omega)
  simpa only [hPF] using hDecay

/-- All positive-order moving endpoint terms vanish at infinity. -/
private theorem moving_inverse_power_tendsto (r h : ℕ) (x : ℝ)
    (hr : 0 < r) :
    Tendsto (fun N : ℕ => 1 / ((N : ℝ) + (h : ℝ) + x)^r)
      atTop (𝓝 0) := by
  have hi : Tendsto (fun N : ℕ => ((N : ℝ) + (h : ℝ) + x)⁻¹)
      atTop (𝓝 0) :=
    (shifted_nat_tendsto_atTop (h : ℝ) x).inv_tendsto_atTop
  simpa only [one_div, ← inv_pow, zero_pow (Nat.ne_of_gt hr)] using hi.pow r

theorem endCorrection_tendsto_zero {n : ℕ} (s : ℕ)
    (a : PoleArray n) (x : ℝ) :
    Tendsto (fun N : ℕ => endCorrection s a N x) atTop (𝓝 0) := by
  have hEnd (r : ℕ) (hr : 0 < r) (h : Fin (n + 1)) :
      Tendsto (fun N : ℕ => finiteEnd r N h.val x) atTop (𝓝 0) := by
    have hl := tendsto_finsetSum (Finset.range h.val)
      (fun l _ => moving_inverse_power_tendsto r l x hr)
    simpa only [finiteEnd, Finset.sum_const_zero] using hl
  have hrow (r : ℕ) (hr : 0 < r) :
      Tendsto (fun N : ℕ => ∑ h : Fin (n + 1), a r h *
        finiteEnd r N h.val x) atTop (𝓝 0) := by
    have hl := tendsto_finsetSum (Finset.univ : Finset (Fin (n + 1)))
      (fun h _ => (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => a r h) atTop (𝓝 (a r h))).mul (hEnd r hr h))
    simpa only [mul_zero, Finset.sum_const_zero] using hl
  have hl := tendsto_finsetSum (Finset.Icc 1 s)
    (fun r hr => hrow r (Finset.mem_Icc.mp hr).1)
  simpa only [endCorrection, Finset.sum_const_zero] using hl

/-- Ordinary positive Hurwitz power series converge for order greater
than one. Comparison is made after shifting away the first term. -/
theorem shifted_power_summable (r : ℕ) (hr : 1 < r) (x : ℝ) (hx : 0 < x) :
    Summable (fun ν : ℕ => 1 / ((ν : ℝ) + x)^r) := by
  have hbase : Summable (fun ν : ℕ => 1 / (ν : ℝ)^r) :=
    Real.summable_one_div_nat_pow.mpr hr
  have hbase' := (summable_nat_add_iff 1).2 hbase
  have htail : Summable (fun ν : ℕ => 1 / (((ν + 1 : ℕ) : ℝ) + x)^r) := by
    apply hbase'.of_nonneg_of_le
    · intro ν
      positivity
    · intro ν
      have hle : (((ν + 1 : ℕ) : ℝ))^r ≤
          (((ν + 1 : ℕ) : ℝ) + x)^r := by
        gcongr <;> linarith
      exact one_div_le_one_div_of_le (by positivity) hle
  exact (summable_nat_add_iff 1).1 htail

/-- Infinite progression readout. The only infinite sums on the right
have odd order at least 3. No divergent simple-pole series is formed. -/
theorem odd_pole_tsum {n : ℕ}
    (s : ℕ) (a : PoleArray n) (x : ℝ) (hx : 0 < x)
    (hOne : poleTotal (antisymmetrizedCoefficients a) 1 = 0)
    (hSum : Summable (fun ν : ℕ =>
      poleExpansion s (antisymmetrizedCoefficients a) ((ν : ℝ) + x))) :
    (∑' ν : ℕ, poleExpansion s (antisymmetrizedCoefficients a)
        ((ν : ℝ) + x)) =
      (∑ r ∈ (Finset.Icc 1 s).filter (fun r => 3 ≤ r ∧ r % 2 = 1),
        poleTotal (antisymmetrizedCoefficients a) r *
          (∑' ν : ℕ, 1 / ((ν : ℝ) + x)^r)) +
        headCorrection s (antisymmetrizedCoefficients a) x := by
  classical
  let A := antisymmetrizedCoefficients a
  let S := (Finset.Icc 1 s).filter (fun r => 3 ≤ r ∧ r % 2 = 1)
  have hmain : Tendsto (fun N : ℕ => ∑ r ∈ S, poleTotal A r *
      baseCutoff r N x) atTop (𝓝 (∑ r ∈ S, poleTotal A r *
        (∑' ν : ℕ, 1 / ((ν : ℝ) + x)^r))) := by
    apply tendsto_finsetSum
    intro r hr
    have hge : 3 ≤ r := (Finset.mem_filter.mp hr).2.1
    have hlim := (shifted_power_summable r (by omega) x hx).hasSum.tendsto_sum_nat
    exact (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => poleTotal A r) atTop (𝓝 (poleTotal A r))).mul hlim
  have hconst : Tendsto (fun _ : ℕ => headCorrection s A x)
      atTop (𝓝 (headCorrection s A x)) := tendsto_const_nhds
  have hright := (hmain.add hconst).add (endCorrection_tendsto_zero s A x)
  have hfinite : (fun N : ℕ => ∑ ν ∈ Finset.range N,
      poleExpansion s A ((ν : ℝ) + x)) =
      fun N => (∑ r ∈ S, poleTotal A r * baseCutoff r N x) +
        headCorrection s A x + endCorrection s A N x :=
    funext (fun N => odd_pole_cutoff s a N x hOne)
  rw [← hfinite] at hright
  exact tendsto_nhds_unique hSum.hasSum.tendsto_sum_nat
    (by simpa only [add_zero] using hright)

end PoleArithmetic


/-! ## TRANS_65 — exact Hurwitz dilation and rational arithmetic receiver

The positive-integer reindexing is proved at finite cutoffs, then passed
to the limit. No analytic continuation or divergent-series splitting is
needed. The source coefficient array and its bounds remain explicit inputs.
-/

namespace DilationArithmetic

open PoleArithmetic Filter Topology

/-- Partition the first b*N natural numbers into N consecutive blocks. -/
theorem sum_range_blocks (f : ℕ → ℝ) (b N : ℕ) :
    (∑ ν ∈ Finset.range N, ∑ j ∈ Finset.range b, f (b * ν + j)) =
      ∑ k ∈ Finset.range (b * N), f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]

theorem sum_Icc_one_eq_range_succ (b : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 b, f j) =
      ∑ j ∈ Finset.range b, f (j + 1) := by
  symm
  refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · intro i hi j hj hij
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    refine ⟨j - 1, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · omega
  · intro j hj
    rfl

def positiveZetaSeries (r : ℕ) : ℝ :=
  ∑' k : ℕ, 1 / ((k : ℝ) + 1)^r

def positiveZetaCutoff (r N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)^r

theorem positiveZetaSeries_eq_riemannZeta (r : ℕ) (hr : 1 < r) :
    positiveZetaSeries r = (riemannZeta (r : ℂ)).re := by
  have hre : 1 < (r : ℂ).re := by
    simp only [Complex.natCast_re]
    exact_mod_cast hr
  have hC : riemannZeta (r : ℂ) =
      ∑' k : ℕ, 1 / ((k : ℂ) + 1)^r := by
    simpa only [Complex.cpow_natCast] using
      zeta_eq_tsum_one_div_nat_add_one_cpow hre
  have hcast : (∑' k : ℕ, 1 / ((k : ℂ) + 1)^r) =
      Complex.ofReal (positiveZetaSeries r) := by
    unfold positiveZetaSeries
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro k
    simp
  rw [hC, hcast, Complex.ofReal_re]

theorem positiveZetaSeries_eq_oddZeta (k : ℕ) :
    positiveZetaSeries (2 * k + 3) = oddZetaValue k := by
  unfold oddZetaValue oddWeight
  exact positiveZetaSeries_eq_riemannZeta _ (by omega)

private theorem dilation_term (b : ℕ) (hb : 0 < b)
    (r ν j : ℕ) :
    1 / ((ν : ℝ) + ((j + 1 : ℕ) : ℝ) / (b : ℝ))^r =
      (b : ℝ)^r * (1 / (((b * ν + j : ℕ) : ℝ) + 1)^r) := by
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  have heq : (ν : ℝ) + ((j + 1 : ℕ) : ℝ) / (b : ℝ) =
      (((b * ν + j : ℕ) : ℝ) + 1) / (b : ℝ) := by
    push_cast
    field_simp [hbR] <;> ring
  rw [heq, div_pow]
  calc
    1 / ((((b * ν + j : ℕ) : ℝ) + 1)^r / (b : ℝ)^r) =
        (b : ℝ)^r / (((b * ν + j : ℕ) : ℝ) + 1)^r := by
      rw [one_div, inv_div]
    _ = _ := by ring

/-- Finite dilation identity with exactly b*N positive integers. -/
theorem hurwitz_dilation_cutoff (b : ℕ) (hb : 0 < b) (r N : ℕ) :
    (∑ j ∈ Finset.Icc 1 b, baseCutoff r N ((j : ℝ) / (b : ℝ))) =
      (b : ℝ)^r * positiveZetaCutoff r (b * N) := by
  unfold baseCutoff positiveZetaCutoff
  calc
    _ = ∑ ν ∈ Finset.range N, ∑ j ∈ Finset.range b,
        1 / ((ν : ℝ) + ((j + 1 : ℕ) : ℝ) / (b : ℝ))^r := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ν hν
      exact sum_Icc_one_eq_range_succ b
        (fun j => 1 / ((ν : ℝ) + (j : ℝ) / (b : ℝ))^r)
    _ = (b : ℝ)^r * (∑ ν ∈ Finset.range N, ∑ j ∈ Finset.range b,
        1 / (((b * ν + j : ℕ) : ℝ) + 1)^r) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν hν
      apply Finset.sum_congr rfl
      intro j hj
      exact dilation_term b hb r ν j
    _ = _ := by
      rw [sum_range_blocks (fun k : ℕ => 1 / ((k : ℝ) + 1)^r) b N]

/-- TRANS_65: actual positive-order Hurwitz power-series multiplication. -/
theorem hurwitz_dilation (b : ℕ) (hb : 0 < b) (r : ℕ) (hr : 1 < r) :
    (∑ j ∈ Finset.Icc 1 b, ∑' ν : ℕ,
      1 / ((ν : ℝ) + (j : ℝ) / (b : ℝ))^r) =
      (b : ℝ)^r * positiveZetaSeries r := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hleft : Tendsto (fun N : ℕ => ∑ j ∈ Finset.Icc 1 b,
        baseCutoff r N ((j : ℝ) / (b : ℝ))) atTop
      (𝓝 (∑ j ∈ Finset.Icc 1 b, ∑' ν : ℕ,
        1 / ((ν : ℝ) + (j : ℝ) / (b : ℝ))^r)) := by
    apply tendsto_finsetSum
    intro j hj
    have hjp : 0 < j := (Finset.mem_Icc.mp hj).1
    have hx : 0 < (j : ℝ) / (b : ℝ) :=
      div_pos (by exact_mod_cast hjp) hbR
    exact (shifted_power_summable r hr _ hx).hasSum.tendsto_sum_nat
  have hcofinal : Tendsto (fun N : ℕ => b * N) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro N
    refine ⟨N, ?_⟩
    intro M hM
    exact le_trans hM (by
      simpa only [one_mul] using
        Nat.mul_le_mul_right M (show 1 ≤ b by omega))
  have hz : Tendsto (positiveZetaCutoff r) atTop (𝓝 (positiveZetaSeries r)) :=
    (shifted_power_summable r hr 1 zero_lt_one).hasSum.tendsto_sum_nat
  have hright : Tendsto (fun N : ℕ => (b : ℝ)^r *
      positiveZetaCutoff r (b * N)) atTop (𝓝 ((b : ℝ)^r * positiveZetaSeries r)) :=
    (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (b : ℝ)^r) atTop (𝓝 ((b : ℝ)^r))).mul
      (hz.comp hcofinal)
  have hfun : (fun N : ℕ => ∑ j ∈ Finset.Icc 1 b,
      baseCutoff r N ((j : ℝ) / (b : ℝ))) =
      fun N => (b : ℝ)^r * positiveZetaCutoff r (b * N) :=
    funext (fun N => hurwitz_dilation_cutoff b hb r N)
  rw [hfun] at hleft
  exact tendsto_nhds_unique hleft hright

theorem hurwitz_dilation_actual_riemannZeta
    (b : ℕ) (hb : 0 < b) (r : ℕ) (hr : 1 < r) :
    (∑ j ∈ Finset.Icc 1 b, ∑' ν : ℕ,
      1 / ((ν : ℝ) + (j : ℝ) / (b : ℝ))^r) =
      (b : ℝ)^r * (riemannZeta (r : ℂ)).re := by
  rw [hurwitz_dilation b hb r hr, positiveZetaSeries_eq_riemannZeta r hr]

/-- The order indexing agrees exactly with the existing odd-zeta index set. -/
theorem odd_orders_reindex (s : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ (Finset.Icc 1 s).filter (fun r => 3 ≤ r ∧ r % 2 = 1), f r) =
      ∑ k ∈ oddIndicesThrough s, f (2 * k + 3) := by
  classical
  symm
  refine Finset.sum_bij (fun k _ => 2 * k + 3) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [oddIndicesThrough, Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  · intro i hi j hj hij
    omega
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_Icc] at hr
    refine ⟨(r - 3) / 2, ?_, ?_⟩
    · simp only [oddIndicesThrough, Finset.mem_filter, Finset.mem_range]
      omega
    · omega
  · intro k hk
    rfl

/-- Combine the progression readout with exact dilation, keeping every
finite head correction. -/
theorem dilated_odd_pole_readout {n : ℕ} (s : ℕ) (a : PoleArray n)
    (b : ℕ) (hb : 0 < b)
    (hOne : poleTotal (antisymmetrizedCoefficients a) 1 = 0)
    (hSum : ∀ j ∈ Finset.Icc 1 b, Summable (fun ν : ℕ =>
      poleExpansion s (antisymmetrizedCoefficients a)
        ((ν : ℝ) + (j : ℝ) / (b : ℝ)))) :
    (∑ j ∈ Finset.Icc 1 b, ∑' ν : ℕ,
      poleExpansion s (antisymmetrizedCoefficients a)
        ((ν : ℝ) + (j : ℝ) / (b : ℝ))) =
      (∑ k ∈ oddIndicesThrough s,
        poleTotal (antisymmetrizedCoefficients a) (2 * k + 3) *
          (b : ℝ)^(2 * k + 3) * oddZetaValue k) +
      ∑ j ∈ Finset.Icc 1 b,
        headCorrection s (antisymmetrizedCoefficients a) ((j : ℝ) / (b : ℝ)) := by
  classical
  let A := antisymmetrizedCoefficients a
  let S := (Finset.Icc 1 s).filter (fun r => 3 ≤ r ∧ r % 2 = 1)
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  calc
    _ = ∑ j ∈ Finset.Icc 1 b,
        ((∑ r ∈ S, poleTotal A r * (∑' ν : ℕ,
          1 / ((ν : ℝ) + (j : ℝ) / (b : ℝ))^r)) +
          headCorrection s A ((j : ℝ) / (b : ℝ))) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjp : 0 < j := (Finset.mem_Icc.mp hj).1
      have hx : 0 < (j : ℝ) / (b : ℝ) :=
        div_pos (by exact_mod_cast hjp) hbR
      exact odd_pole_tsum s a _ hx hOne (hSum j hj)
    _ = (∑ r ∈ S, poleTotal A r *
        (∑ j ∈ Finset.Icc 1 b, ∑' ν : ℕ,
          1 / ((ν : ℝ) + (j : ℝ) / (b : ℝ))^r)) +
        ∑ j ∈ Finset.Icc 1 b, headCorrection s A ((j : ℝ) / (b : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (∑ r ∈ S, poleTotal A r * ((b : ℝ)^r * positiveZetaSeries r)) +
        ∑ j ∈ Finset.Icc 1 b, headCorrection s A ((j : ℝ) / (b : ℝ)) := by
      apply congrArg (· + (∑ j ∈ Finset.Icc 1 b,
        headCorrection s A ((j : ℝ) / (b : ℝ))))
      apply Finset.sum_congr rfl
      intro r hr
      have hr' : 1 < r := by
        have h := (Finset.mem_filter.mp hr).2.1
        omega
      rw [hurwitz_dilation b hb r hr']
    _ = _ := by
      dsimp only [S]
      rw [odd_orders_reindex]
      apply congrArg (· + (∑ j ∈ Finset.Icc 1 b,
        headCorrection s A ((j : ℝ) / (b : ℝ))))
      apply Finset.sum_congr rfl
      intro k hk
      rw [positiveZetaSeries_eq_oddZeta]
      ring

/-- The actual rational coefficient array, not arbitrary real moments. -/
abbrev RationalPoleArray (n : ℕ) := ℕ → Fin (n + 1) → ℚ

def realPoleArray {n : ℕ} (a : RationalPoleArray n) : PoleArray n :=
  fun r h => (a r h : ℝ)

def rationalAntisymmetrized {n : ℕ} (a : RationalPoleArray n)
    (r : ℕ) (h : Fin (n + 1)) : ℚ :=
  (a r h - (-1 : ℚ)^r * a r h.rev) / 2

/-- No denominator penalty arises if the source array already satisfies
the reflection law. This lemma does not infer that law from integrality. -/
theorem rationalAntisymmetrized_eq_of_reflection {n : ℕ}
    (a : RationalPoleArray n) (r : ℕ)
    (hRef : ∀ h : Fin (n + 1), a r h.rev = -((-1 : ℚ)^r) * a r h)
    (h : Fin (n + 1)) :
    rationalAntisymmetrized a r h = a r h := by
  unfold rationalAntisymmetrized
  rw [hRef h]
  rcases Nat.even_or_odd r with he | ho
  · rw [he.neg_one_pow]
    ring
  · rw [ho.neg_one_pow]
    ring

def rationalPoleTotal {n : ℕ} (a : RationalPoleArray n) (r : ℕ) : ℚ :=
  ∑ h : Fin (n + 1), rationalAntisymmetrized a r h

def rationalHead {n : ℕ} (s : ℕ) (a : RationalPoleArray n) (x : ℚ) : ℚ :=
  -∑ r ∈ Finset.Icc 1 s, ∑ h : Fin (n + 1),
    rationalAntisymmetrized a r h *
      (∑ l ∈ Finset.range h.val, 1 / ((l : ℚ) + x)^r)

def rationalBlockCorrection {n : ℕ} (s : ℕ)
    (a : RationalPoleArray n) (b : ℕ) : ℚ :=
  ∑ j ∈ Finset.Icc 1 b, rationalHead s a ((j : ℚ) / (b : ℚ))

theorem rationalAntisymmetrized_cast {n : ℕ} (a : RationalPoleArray n)
    (r : ℕ) (h : Fin (n + 1)) :
    (rationalAntisymmetrized a r h : ℝ) =
      antisymmetrizedCoefficients (realPoleArray a) r h := by
  simp [rationalAntisymmetrized, antisymmetrizedCoefficients, realPoleArray]

theorem rationalPoleTotal_cast {n : ℕ} (a : RationalPoleArray n) (r : ℕ) :
    (rationalPoleTotal a r : ℝ) =
      poleTotal (antisymmetrizedCoefficients (realPoleArray a)) r := by
  simp only [rationalPoleTotal, poleTotal, Rat.cast_sum, rationalAntisymmetrized_cast]

theorem rationalHead_cast {n : ℕ} (s : ℕ) (a : RationalPoleArray n) (x : ℚ) :
    (rationalHead s a x : ℝ) =
      headCorrection s (antisymmetrizedCoefficients (realPoleArray a)) (x : ℝ) := by
  simp only [rationalHead, headCorrection, finiteHead, Rat.cast_neg,
    Rat.cast_sum, Rat.cast_mul, rationalAntisymmetrized_cast, Rat.cast_div,
    Rat.cast_one, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast]

theorem rationalBlockCorrection_cast {n : ℕ} (s : ℕ)
    (a : RationalPoleArray n) (b : ℕ) :
    (rationalBlockCorrection s a b : ℝ) =
      ∑ j ∈ Finset.Icc 1 b,
        headCorrection s (antisymmetrizedCoefficients (realPoleArray a))
          ((j : ℝ) / (b : ℝ)) := by
  simp only [rationalBlockCorrection, Rat.cast_sum, rationalHead_cast,
    Rat.cast_div, Rat.cast_natCast]

/-- Exact source expansion and first-order decay are still obligations.
The nonpole condition explicitly excludes t=-h, 0<=h<=n. -/
structure PearsonRationalPoleCertificate
    (D : PublishedPearsonParameters) (P : Polynomial ℝ) where
  coefficients : RationalPoleArray D.n
  expansion : ∀ t : ℝ, (∀ h : Fin (D.n + 1), t + (h.val : ℝ) ≠ 0) →
    poleExpansion D.s (realPoleArray coefficients) t = sourceQ D P t
  decay : Tendsto (fun N : ℕ => ((N : ℝ) + 1) *
      sourceQ D P ((N : ℝ) + 1)) atTop (𝓝 0)

/-- Symmetrization preserves the actual expansion at positive arguments,
using the source's odd reflection identity. -/
theorem PearsonRationalPoleCertificate.positive_readout
    {D : PublishedPearsonParameters} {P : Polynomial ℝ}
    (A : PearsonRationalPoleCertificate D P) (t : ℝ) (ht : 0 < t) :
    poleExpansion D.s
        (antisymmetrizedCoefficients (realPoleArray A.coefficients)) t =
      sourceQ D P t := by
  apply sourceQ_of_antisymmetrized_expansion
  · apply A.expansion
    intro h
    exact ne_of_gt (add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg h.val))
  · apply A.expansion
    intro h
    have hnat : h.val ≤ D.n := by omega
    have hreal : (h.val : ℝ) ≤ (D.n : ℝ) := by exact_mod_cast hnat
    exact ne_of_lt (by linarith)

theorem PearsonRationalPoleCertificate.simplePoleZero
    {D : PublishedPearsonParameters} {P : Polynomial ℝ}
    (A : PearsonRationalPoleCertificate D P) :
    poleTotal (antisymmetrizedCoefficients (realPoleArray A.coefficients)) 1 = 0 :=
  source_simple_poleTotal_zero_of_decay D P _
    (fun N => A.positive_readout _ (by positivity)) A.decay

/-- The actual source progression block now has the ordinary odd-zeta
readout with explicitly defined rational coefficients and corrections. -/
theorem source_progression_dilation_readout
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (P : Polynomial ℝ) (hP : NAdmissible D P)
    (hConv : RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE D W)
    (A : PearsonRationalPoleCertificate D P)
    (b : ℕ) (hb : b ∈ D.PsiB) :
    (∑ j ∈ Finset.Icc 1 b, ∑' ν : ℕ,
      sourceQ D P ((ν : ℝ) + (j : ℝ) / (b : ℝ))) =
      (∑ k ∈ oddIndicesThrough D.s,
        (rationalPoleTotal A.coefficients (2 * k + 3) : ℝ) *
          (b : ℝ)^(2 * k + 3) * oddZetaValue k) +
        (rationalBlockCorrection D.s A.coefficients b : ℝ) := by
  obtain ⟨C⟩ := hConv
  have hbpos := D.PsiB_pos b hb
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
  have heq (j : ℕ) (hj : j ∈ Finset.Icc 1 b) (ν : ℕ) :
      poleExpansion D.s
        (antisymmetrizedCoefficients (realPoleArray A.coefficients))
        ((ν : ℝ) + (j : ℝ) / (b : ℝ)) =
      sourceQ D P ((ν : ℝ) + (j : ℝ) / (b : ℝ)) := by
    have hjp : 0 < j := (Finset.mem_Icc.mp hj).1
    apply A.positive_readout
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg ν)
      (div_pos (by exact_mod_cast hjp) hbR)
  have hSum (j : ℕ) (hj : j ∈ Finset.Icc 1 b) :
      Summable (fun ν : ℕ => poleExpansion D.s
        (antisymmetrizedCoefficients (realPoleArray A.coefficients))
        ((ν : ℝ) + (j : ℝ) / (b : ℝ))) := by
    apply Summable.of_norm
    simp_rw [Real.norm_eq_abs, heq j hj, sourceQ]
    exact C.summable P hP b hb j hj
  calc
    _ = ∑ j ∈ Finset.Icc 1 b, ∑' ν : ℕ, poleExpansion D.s
          (antisymmetrizedCoefficients (realPoleArray A.coefficients))
          ((ν : ℝ) + (j : ℝ) / (b : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply tsum_congr
      intro ν
      exact (heq j hj ν).symm
    _ = _ := by
      simpa only [rationalPoleTotal_cast, rationalBlockCorrection_cast] using
        dilated_odd_pole_readout D.s (realPoleArray A.coefficients)
          b hbpos A.simplePoleZero hSum


/-- Cast of the exact integer power sum used by the elimination kernel. -/
theorem integerPowerSum_cast_real (D : PublishedPearsonParameters)
    (W : EliminatingWeights D) (k : ℕ) :
    (integerPowerSum D W k : ℝ) =
      ∑ b : D.PsiB, (integerizedKernelWeight W.weight b : ℝ) *
        (b.val : ℝ)^(2 * k + 3) := by
  simp only [integerPowerSum, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast]

/-- The actual weighted functional is expressed in the integer
elimination power sums. This is finite linearity after the proven
progression dilation. -/
theorem source_functional_dilation_readout
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (P : Polynomial ℝ) (hP : NAdmissible D P)
    (hConv : RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE D W)
    (A : PearsonRationalPoleCertificate D P) :
    pearsonFunctional D (fun b => integerizedKernelWeight W.weight b) P =
      (D.A0 : ℝ) * (
        (∑ b : D.PsiB, (integerizedKernelWeight W.weight b : ℝ) *
          (rationalBlockCorrection D.s A.coefficients b.val : ℝ)) +
        ∑ k ∈ oddIndicesThrough D.s,
          (integerPowerSum D W k : ℝ) *
            (rationalPoleTotal A.coefficients (2 * k + 3) : ℝ) *
            oddZetaValue k) := by
  classical
  let w : D.PsiB → ℝ := fun b => (integerizedKernelWeight W.weight b : ℝ)
  let c : ℕ → ℝ := fun k => (rationalPoleTotal A.coefficients (2 * k + 3) : ℝ)
  let C : D.PsiB → ℝ := fun b => (rationalBlockCorrection D.s A.coefficients b.val : ℝ)
  let F : D.PsiB → ℝ := fun b =>
    ∑ j ∈ Finset.Icc 1 b.val, ∑' ν : ℕ,
      sourceQ D P ((ν : ℝ) + (j : ℝ) / (b.val : ℝ))
  have hBlock (b : D.PsiB) :
      F b = (∑ k ∈ oddIndicesThrough D.s,
        c k * (b.val : ℝ)^(2 * k + 3) * oddZetaValue k) + C b :=
    source_progression_dilation_readout D W P hP hConv A b.val b.property
  have hSwap :
      (∑ b : D.PsiB, w b *
        (∑ k ∈ oddIndicesThrough D.s,
          c k * (b.val : ℝ)^(2 * k + 3) * oddZetaValue k)) =
        ∑ k ∈ oddIndicesThrough D.s,
          (integerPowerSum D W k : ℝ) * c k * oddZetaValue k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integerPowerSum_cast_real]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    dsimp only [w]
    ring
  change (D.A0 : ℝ) * (∑ b : D.PsiB, w b * F b) =
    (D.A0 : ℝ) * ((∑ b : D.PsiB, w b * C b) +
      ∑ k ∈ oddIndicesThrough D.s,
        (integerPowerSum D W k : ℝ) * c k * oddZetaValue k)
  apply congrArg ((D.A0 : ℝ) * ·)
  simp_rw [hBlock, mul_add]
  rw [Finset.sum_add_distrib, hSwap, add_comm]

/-- The previously independent scaled weighted readout now follows
from the actual rational pole data and convergence. -/
theorem source_scaled_dilation_readout
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (P : Polynomial ℝ) (hP : NAdmissible D P)
    (hConv : RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE D W)
    (A : PearsonRationalPoleCertificate D P) :
    (sourceLCM D.n : ℝ)^D.s *
        pearsonFunctional D (fun b => integerizedKernelWeight W.weight b) P =
      (D.A0 : ℝ) * (∑ b : D.PsiB,
        (integerizedKernelWeight W.weight b : ℝ) *
          ((sourceLCM D.n : ℝ)^D.s *
            (rationalBlockCorrection D.s A.coefficients b.val : ℝ))) +
      ∑ k ∈ oddIndicesThrough D.s,
        (integerPowerSum D W k : ℝ) *
          ((sourceLCM D.n : ℝ)^D.s *
            (rationalPoleTotal A.coefficients (2 * k + 3) : ℝ)) *
          ((D.A0 : ℝ) * oddZetaValue k) := by
  classical
  let d : ℝ := (sourceLCM D.n : ℝ)^D.s
  let w : D.PsiB → ℝ := fun b => (integerizedKernelWeight W.weight b : ℝ)
  let c : ℕ → ℝ := fun k => (rationalPoleTotal A.coefficients (2 * k + 3) : ℝ)
  let C : D.PsiB → ℝ := fun b => (rationalBlockCorrection D.s A.coefficients b.val : ℝ)
  let S : ℕ → ℝ := fun k => (integerPowerSum D W k : ℝ)
  let u : ℝ := ∑ b : D.PsiB, w b * C b
  let v : ℝ := ∑ k ∈ oddIndicesThrough D.s, S k * c k * oddZetaValue k
  have h₁ : (D.A0 : ℝ) * (d * u) =
      (D.A0 : ℝ) * (∑ b : D.PsiB, w b * (d * C b)) := by
    apply congrArg ((D.A0 : ℝ) * ·)
    unfold u
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    ring
  have h₂ : (d * (D.A0 : ℝ)) * v =
      ∑ k ∈ oddIndicesThrough D.s, S k * (d * c k) *
        ((D.A0 : ℝ) * oddZetaValue k) := by
    unfold v
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [source_functional_dilation_readout D W P hP hConv A]
  change d * ((D.A0 : ℝ) * (u + v)) = _
  calc
    _ = (D.A0 : ℝ) * (d * u) + (d * (D.A0 : ℝ)) * v := by ring
    _ = _ := congrArg₂ (· + ·) h₁ h₂

/-- Only denominator bounds on the selected rational pole array are
required here. The symmetrized coefficients are the actual coefficients
used by the constructed receiver; raw-array integrality is not silently
assumed to survive division by two. -/
structure PearsonPoleDenominatorBounds
    (D : PublishedPearsonParameters) (P : Polynomial ℝ)
    (A : PearsonRationalPoleCertificate D P) : Prop where
  correction_integral : ∀ b : D.PsiB,
    HasIntegerValue ((sourceLCM D.n : ℝ)^D.s *
      (rationalBlockCorrection D.s A.coefficients b.val : ℝ))
  coefficient_integral : ∀ k ∈ oddIndicesThrough D.s,
    HasIntegerValue ((sourceLCM D.n : ℝ)^D.s *
      (rationalPoleTotal A.coefficients (2 * k + 3) : ℝ))

def PearsonRationalPoleCertificate.toPartialFractionArithmetic
    {D : PublishedPearsonParameters} {P : Polynomial ℝ}
    (A : PearsonRationalPoleCertificate D P)
    (W : EliminatingWeights D) (hP : NAdmissible D P)
    (hConv : RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE D W)
    (B : PearsonPoleDenominatorBounds D P A) :
    PearsonPartialFractionArithmetic D W P where
  correction := fun b => rationalBlockCorrection D.s A.coefficients b.val
  coefficient := fun k => rationalPoleTotal A.coefficients (2 * k + 3)
  correction_integral := B.correction_integral
  coefficient_integral := B.coefficient_integral
  scaled_readout := source_scaled_dilation_readout D W P hP hConv A

theorem basis_product_admissible (D : PublishedPearsonParameters)
    (m : ℕ) (hm : AdmissibleHankelSize D m) (i j : Fin m) :
    NAdmissible D (sourceBasis D.n i.val * sourceBasis D.n j.val) := by
  have hd : (sourceBasis D.n i.val * sourceBasis D.n j.val).natDegree ≤
      i.val + j.val :=
    (Polynomial.natDegree_mul_le).trans
      (Nat.add_le_add (sourceBasis_degree_le D.n i.val)
        (sourceBasis_degree_le D.n j.val))
  unfold NAdmissible
  have hi := i.isLt
  have hj := j.isLt
  have hbound := hm.2
  omega

/-- Local exact pole data and denominator bounds for the needed basis
products. No independent weighted readout or zeta multiplication input. -/
def RE_PEARSON_RATIONAL_POLE_DATA (D : PublishedPearsonParameters) : Prop :=
  ∀ m, AdmissibleHankelSize D m → ∀ i j : Fin m,
    ∃ A : PearsonRationalPoleCertificate D
      (sourceBasis D.n i.val * sourceBasis D.n j.val),
      PearsonPoleDenominatorBounds D
        (sourceBasis D.n i.val * sourceBasis D.n j.val) A

theorem partial_fraction_arithmetic_of_rational_poles
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (hConv : RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE D W)
    (hPole : RE_PEARSON_RATIONAL_POLE_DATA D) :
    RE_PEARSON_PARTIAL_FRACTION_ARITHMETIC D W := by
  intro m hm i j
  obtain ⟨A, B⟩ := hPole m hm i j
  exact ⟨A.toPartialFractionArithmetic W
    (basis_product_admissible D m hm i j) hConv B⟩

/-- The localized source receiver has exact pole data, their arithmetic
bounds, convergence, and the two analytic determinant gates. -/
structure PearsonDilationResearchInstance (D : PublishedPearsonParameters) where
  series_convergence : ∀ W : EliminatingWeights D,
    RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE D W
  sizes : ∀ W : EliminatingWeights D, PearsonSourceSizeSelection D
  pole_data : RE_PEARSON_RATIONAL_POLE_DATA D
  nonvanishing : ∀ W : EliminatingWeights D,
    RE_PEARSON_NONVANISHING D W (sourceAlignedDeterminantScale D W (sizes W))
  analytic_smallness : ∀ W : EliminatingWeights D,
    RE_PEARSON_ANALYTIC_SMALLNESS D W (sourceAlignedDeterminantScale D W (sizes W))

def PearsonDilationResearchInstance.toPochhammerResearchInstance
    {D : PublishedPearsonParameters} (R : PearsonDilationResearchInstance D) :
    PearsonPochhammerResearchInstance D where
  series_convergence := R.series_convergence
  sizes := R.sizes
  partial_fraction := fun W =>
    partial_fraction_arithmetic_of_rational_poles D W
      (R.series_convergence W) R.pole_data
  nonvanishing := R.nonvanishing
  analytic_smallness := R.analytic_smallness

theorem conditional_count_of_rational_poles
    (D : PublishedPearsonParameters) (R : PearsonDilationResearchInstance D) :
    D.PsiB.card ≤ D.irrationalIndices.card :=
  conditional_count_of_pochhammer D R.toPochhammerResearchInstance

/-- The cofinal receiver still requires the source parameter family and
appropriate instances. It does not assert an individual odd-zeta value
is irrational. -/
structure OddZetaDilationResearchProgram where
  family : PearsonParameterFamily
  instanceFor : ∀ (s : ℕ) (hs : family.threshold < s) (ho : s % 2 = 1),
    PearsonDilationResearchInstance (family.parameters s hs ho)

def OddZetaDilationResearchProgram.toPochhammerResearchProgram
    (R : OddZetaDilationResearchProgram) : OddZetaPochhammerResearchProgram where
  family := R.family
  instanceFor := fun s hs ho => (R.instanceFor s hs ho).toPochhammerResearchInstance

theorem ODD_ZETA_DILATION_RE_CONDITIONAL_CLOSURE
    (R : OddZetaDilationResearchProgram) :
    ∀ M : ℕ, ∃ s : ℕ, ∃ hs : R.family.threshold < s,
      ∃ ho : s % 2 = 1,
        M ≤ (R.family.parameters s hs ho).irrationalIndices.card :=
  ODD_ZETA_POCHHAMMER_RE_CONDITIONAL_CLOSURE R.toPochhammerResearchProgram

end DilationArithmetic

end ZetaOdd.PearsonPochhammer
