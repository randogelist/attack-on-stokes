import Mathlib
import OddZetaSOLOBOLOAX_uncompiled

/-!
# TRANS_60 — published Pearson functional and determinant receiver [UNCOMPILED]

This file models the actual weighted Pochhammer construction used in the
quantitative odd-zeta irrationality argument.

Important separation:
* the SOLOBOLO AX models the canonical Hurwitz moments
    zeta(s) - H_n^(s);
* this file models the distinct weighted Pearson functional L_n built from
  R_n(t), arithmetic progressions j/b, and elimination weights w_b.
The Pearson Hankel determinant is not identified with the canonical
L2(0,1) Gram matrix by this file. Any such identification requires a
separate exact adapter theorem.
-/

noncomputable section
open scoped BigOperators

namespace ZetaOdd.PearsonPublished

open ZetaOdd.SOLOBOLO

/-- Rising factorial (x)_m. -/
def rising (x : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ Finset.range m, (x + (j : ℝ))

/-- Indices k for odd zeta values ζ(3), ζ(5), ... not exceeding s. -/
def oddIndicesThrough (s : ℕ) : Finset ℕ :=
  (Finset.range (s + 1)).filter (fun k => 2 * k + 3 ≤ s)

/--
Finite parameters for the published Pearson construction.
The actual arithmetic definitions of PsiB and ZB are represented by finite
sets together with their source properties; A1 and A2 are the positive scale
factors from the rational function.
-/
structure PublishedPearsonParameters where
  s : ℕ
  n : ℕ
  s_odd : s % 2 = 1
  s_large : 100 < s
  n_even : n % 2 = 0
  n_pos : 0 < n
  B : ℝ
  B_gt_one : 1 < B
  B_range : B ^ 2 < (s : ℝ) / 100
  PsiB : Finset ℕ
  PsiB_pos : ∀ b ∈ PsiB, 0 < b
  ZB : Finset ℚ
  ZB_pos : ∀ θ ∈ ZB, 0 < θ
  ZB_lt_one : ∀ θ ∈ ZB, θ < 1
  ZB_reflection : ∀ θ ∈ ZB, 1 - θ ∈ ZB
  ZB_card_le_s : ZB.card ≤ s
  ZB_card_bound : (ZB.card : ℝ) ≤ B ^ 2
  A1 : ℝ
  A1_pos : 0 < A1
  A2 : ℝ
  A2_pos : 0 < A2
  A0 : ℕ
  A0_pos : 0 < A0
  irrationalIndices : Finset ℕ
  irrationalIndices_spec :
    ∀ k : ℕ,
      (k ∈ irrationalIndices ↔
        k ∈ oddIndicesThrough s ∧ Irrational (oddZetaValue k))
  rational_values_common_denominator :
    ∀ k ∈ oddIndicesThrough s, k ∉ irrationalIndices →
      ∃ z : ℤ, (A0 : ℝ) * oddZetaValue k = (z : ℝ)

/-- The exact Pochhammer rational function R_n(t) from the published construction. -/
def Rn (D : PublishedPearsonParameters) (t : ℝ) : ℝ :=
  D.A1 ^ D.n *
    D.A2 ^ D.n *
    (Nat.factorial D.n : ℝ) ^ (D.s - D.ZB.card) *
    (∏ θ ∈ D.ZB, rising (t + (θ : ℝ)) D.n) /
    (rising t (D.n + 1)) ^ D.s

/-- Symmetrized polynomial factor P(t+n/2)+P(-t-n/2). -/
def symmetrizedPolynomialValue
    (D : PublishedPearsonParameters) (P : Polynomial ℝ) (t : ℝ) : ℝ :=
  P.eval (t + (D.n : ℝ) / 2) +
    P.eval (-t - (D.n : ℝ) / 2)

/-- The degree-admissibility condition from the published construction. -/
def NAdmissible (D : PublishedPearsonParameters)
    (P : Polynomial ℝ) : Prop :=
  P.natDegree + 2 ≤ (D.n + 1) * D.s - D.n * D.ZB.card

/--
Absolute-convergence obligation for the defining weighted progression
series. The source proves this for every n-admissible polynomial because
the symmetrized rational summand is O(t^(-2)).
-/
structure PearsonSeriesConvergence
    (D : PublishedPearsonParameters) (w : D.PsiB → ℤ) where
  summable :
    ∀ P : Polynomial ℝ, NAdmissible D P →
      ∀ b ∈ D.PsiB, ∀ j ∈ Finset.Icc 1 b,
        Summable (fun ν : ℕ =>
          |Rn D ((ν : ℝ) + (j : ℝ) / (b : ℝ)) *
            symmetrizedPolynomialValue D P
              ((ν : ℝ) + (j : ℝ) / (b : ℝ))|)

/--
The same Pearson progression functional evaluated on rational elimination
weights. This is the comparison functional used to track the common
denominator introduced by integerization.
-/
noncomputable def pearsonFunctionalRat
    (D : PublishedPearsonParameters) (v : D.PsiB → ℚ)
    (P : Polynomial ℝ) : ℝ :=
  (D.A0 : ℝ) *
    ∑ b : D.PsiB,
      (v b : ℝ) *
        ∑ j ∈ Finset.Icc 1 b.1,
          ∑' ν : ℕ,
            Rn D ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ)) *
              symmetrizedPolynomialValue D P
                ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ))

/-- The weighted arithmetic-progression Pearson functional L_n(P). -/
noncomputable def pearsonFunctional
    (D : PublishedPearsonParameters) (w : D.PsiB → ℤ)
    (P : Polynomial ℝ) : ℝ :=
  (D.A0 : ℝ) *
    ∑ b : D.PsiB,
      (w b : ℝ) *
        ∑ j ∈ Finset.Icc 1 b.1,
          ∑' ν : ℕ,
            Rn D ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ)) *
              symmetrizedPolynomialValue D P
                ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ))

/-- The Hankel matrix associated with the actual Pearson functional. -/
noncomputable def pearsonHankel
    (D : PublishedPearsonParameters) (w : D.PsiB → ℤ) (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    pearsonFunctional D w (Polynomial.X ^ (i.val + j.val))

/-- The actual determinant Delta_{n,m}=det(L_n(t^(i+j))). -/
noncomputable def pearsonDeterminant
    (D : PublishedPearsonParameters) (w : D.PsiB → ℤ) (m : ℕ) : ℝ :=
  (pearsonHankel D w m).det

/-- Admissible Hankel sizes from 2m <= (n+1)s - n|Z_B|. -/
def AdmissibleHankelSize
    (D : PublishedPearsonParameters) (m : ℕ) : Prop :=
  0 < m ∧ 2 * m ≤ (D.n + 1) * D.s - D.n * D.ZB.card

/--
The elimination vector is obtained from the finite rational power matrix.
The source presents integer weights; multiplying the rational kernel vector
by the product of its finitely many denominators gives those integer weights.
The Pearson functional and determinant below consume this integerized vector.
The exact rational-to-integer normalization transport is proved after the
integerization lemmas.
-/

/-- The finite rational power matrix: irrational indices by dilation indices. -/
def pearsonPowerMatrix (D : PublishedPearsonParameters) :
    Matrix D.irrationalIndices D.PsiB ℚ :=
  fun k b => (b.1 : ℚ) ^ (2 * k.1 + 3)

/-- Rank-nullity gives a nonzero rational vector annihilating every irrational row. -/
theorem exists_nonzero_rational_power_kernel
    (D : PublishedPearsonParameters)
    (hcard : D.irrationalIndices.card < D.PsiB.card) :
    ∃ v : D.PsiB → ℚ, v ≠ 0 ∧
      ∀ k : D.irrationalIndices,
        ∑ b : D.PsiB,
          v b * (b.1 : ℚ) ^ (2 * k.1 + 3) = 0 := by
  let A := pearsonPowerMatrix D
  have hdim :
      Module.finrank ℚ (D.irrationalIndices → ℚ) <
        Module.finrank ℚ (D.PsiB → ℚ) := by
    simpa only [Module.finrank_pi, Fintype.card_coe] using hcard
  have hker : LinearMap.ker A.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨v, hv, hvne⟩ := (LinearMap.ker A.mulVecLin).ne_bot_iff.mp hker
  refine ⟨v, hvne, ?_⟩
  intro k
  have hzero : A.mulVecLin v = 0 := LinearMap.mem_ker.mp hv
  have hk := congrFun hzero k
  simpa [A, pearsonPowerMatrix, Matrix.mulVec, dotProduct, mul_comm] using hk

/-- Rational elimination weights on the finite dilation set. -/
structure EliminatingWeights (D : PublishedPearsonParameters) where
  weight : D.PsiB → ℚ
  nonzero : ∃ b, weight b ≠ 0
  annihilates_irrational_indices :
    ∀ k : D.irrationalIndices,
      ∑ b : D.PsiB,
        weight b * (b.1 : ℚ) ^ (2 * k.1 + 3) = 0

/-- Common positive denominator of a finite rational elimination vector. -/
def kernelWeightDenominator {D : PublishedPearsonParameters}
    (v : D.PsiB → ℚ) : ℕ :=
  ∏ b : D.PsiB, (v b).den

/-- Positivity of the common denominator. -/
theorem kernelWeightDenominator_pos
    {D : PublishedPearsonParameters} (v : D.PsiB → ℚ) :
    0 < kernelWeightDenominator v := by
  unfold kernelWeightDenominator
  exact Finset.prod_pos fun b hb => Rat.den_pos (v b)

/-- Integer weight obtained by clearing every rational coordinate denominator. -/
def integerizedKernelWeight {D : PublishedPearsonParameters}
    (v : D.PsiB → ℚ) (b : D.PsiB) : ℤ :=
  (v b).num * (kernelWeightDenominator v / (v b).den : ℕ)

/-- Each integerized coordinate is the same common scalar times its rational coordinate. -/
theorem integerizedKernelWeight_cast
    {D : PublishedPearsonParameters} (v : D.PsiB → ℚ) (b : D.PsiB) :
    (integerizedKernelWeight v b : ℚ) =
      (kernelWeightDenominator v : ℚ) * v b := by
  have hdiv : (v b).den ∣ kernelWeightDenominator v :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
  have hmulNat :
      (v b).den * (kernelWeightDenominator v / (v b).den) =
        kernelWeightDenominator v :=
    Nat.mul_div_cancel' hdiv
  have hmulRat :
      (v b).den * ((kernelWeightDenominator v / (v b).den : ℕ) : ℚ) =
        (kernelWeightDenominator v : ℚ) := by
    exact_mod_cast hmulNat
  have hden : ((v b).den : ℚ) ≠ 0 := by
    exact_mod_cast (Rat.den_nz (v b))
  have hquot :
      ((kernelWeightDenominator v / (v b).den : ℕ) : ℚ) =
        (kernelWeightDenominator v : ℚ) / ((v b).den : ℚ) := by
    apply (eq_div_iff hden).2
    simpa [mul_comm] using hmulRat
  calc
    (integerizedKernelWeight v b : ℚ) =
        ((v b).num : ℚ) *
          ((kernelWeightDenominator v / (v b).den : ℕ) : ℚ) := by
      simp [integerizedKernelWeight]
    _ = ((v b).num : ℚ) *
          ((kernelWeightDenominator v : ℚ) / ((v b).den : ℚ)) := by
      rw [hquot]
    _ = (kernelWeightDenominator v : ℚ) *
          (((v b).num : ℚ) / ((v b).den : ℚ)) := by
      ring
    _ = (kernelWeightDenominator v : ℚ) * v b := by
      rw [Rat.num_div_den]

/-- The integerized functional is the rational-weight functional scaled by D(v). -/
theorem pearsonFunctional_integerized_eq_commonDenominator
    (D : PublishedPearsonParameters) (v : D.PsiB → ℚ)
    (P : Polynomial ℝ) :
    pearsonFunctional D (fun b => integerizedKernelWeight v b) P =
      (kernelWeightDenominator v : ℝ) * pearsonFunctionalRat D v P := by
  have hweight (b : D.PsiB) :
      (integerizedKernelWeight v b : ℝ) =
        (kernelWeightDenominator v : ℝ) * (v b : ℝ) := by
    exact_mod_cast integerizedKernelWeight_cast v b
  unfold pearsonFunctional pearsonFunctionalRat
  calc
    (D.A0 : ℝ) *
        ∑ b : D.PsiB,
          (integerizedKernelWeight v b : ℝ) *
            ∑ j ∈ Finset.Icc 1 b.1,
              ∑' ν : ℕ,
                Rn D ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ)) *
                  symmetrizedPolynomialValue D P
                    ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ))
      =
      (D.A0 : ℝ) *
        ∑ b : D.PsiB,
          ((kernelWeightDenominator v : ℝ) * (v b : ℝ)) *
            ∑ j ∈ Finset.Icc 1 b.1,
              ∑' ν : ℕ,
                Rn D ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ)) *
                  symmetrizedPolynomialValue D P
                    ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ)) := by
        congr 2
        apply Finset.sum_congr rfl
        intro b hb
        rw [hweight b]
    _ =
      (D.A0 : ℝ) *
        ((kernelWeightDenominator v : ℝ) *
          ∑ b : D.PsiB,
            (v b : ℝ) *
              ∑ j ∈ Finset.Icc 1 b.1,
                ∑' ν : ℕ,
                  Rn D ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ)) *
                    symmetrizedPolynomialValue D P
                      ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ))) := by
        congr 2
        rw [Finset.mul_sum]
    _ = (kernelWeightDenominator v : ℝ) *
          ((D.A0 : ℝ) *
            ∑ b : D.PsiB,
              (v b : ℝ) *
                ∑ j ∈ Finset.Icc 1 b.1,
                  ∑' ν : ℕ,
                    Rn D ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ)) *
                      symmetrizedPolynomialValue D P
                        ((ν : ℝ) + (j : ℝ) / (b.1 : ℝ))) := by
          ring

/-- The Hankel matrix associated with the actual Pearson functional. -/
noncomputable def pearsonHankel
    (D : PublishedPearsonParameters) (w : D.PsiB → ℤ) (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    pearsonFunctional D w (Polynomial.X ^ (i.val + j.val))

/-- Hankel matrix associated with rational elimination weights. -/
noncomputable def pearsonHankelRat
    (D : PublishedPearsonParameters) (v : D.PsiB → ℚ) (m : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    pearsonFunctionalRat D v (Polynomial.X ^ (i.val + j.val))

/-- Determinant associated with the rational-weight Pearson functional. -/
noncomputable def pearsonDeterminantRat
    (D : PublishedPearsonParameters) (v : D.PsiB → ℚ) (m : ℕ) : ℝ :=
  (pearsonHankelRat D v m).det

/-- Integerized and rational-weight Hankel matrices differ by the common scalar. -/
theorem pearsonHankel_integerized_eq_commonDenominator
    (D : PublishedPearsonParameters) (v : D.PsiB → ℚ) (m : ℕ) :
    pearsonHankel D (fun b => integerizedKernelWeight v b) m =
      (kernelWeightDenominator v : ℝ) • pearsonHankelRat D v m := by
  ext i j
  exact pearsonFunctional_integerized_eq_commonDenominator D v
    (Polynomial.X ^ (i.val + j.val))

/-- The integerized Pearson determinant is D(v)^m times the rational-weight determinant. -/
theorem pearsonDeterminant_integerized_eq_commonDenominator_pow
    (D : PublishedPearsonParameters) (v : D.PsiB → ℚ) (m : ℕ) :
    pearsonDeterminant D (fun b => integerizedKernelWeight v b) m =
      (kernelWeightDenominator v : ℝ) ^ m * pearsonDeterminantRat D v m := by
  unfold pearsonDeterminant pearsonDeterminantRat
  rw [pearsonHankel_integerized_eq_commonDenominator, Matrix.det_smul,
    Fintype.card_fin]

/-- Rational normalization after integerizing the weights: divide by D(v)^m. -/
def integerizedPearsonNormalization
    {D : PublishedPearsonParameters} (v : D.PsiB → ℚ)
    (normalizationRat : ℕ → ℚ) (m : ℕ) : ℚ :=
  normalizationRat m / (kernelWeightDenominator v : ℚ) ^ m

/-- The transported normalization remains positive. -/
theorem integerizedPearsonNormalization_pos
    {D : PublishedPearsonParameters} (v : D.PsiB → ℚ)
    (normalizationRat : ℕ → ℚ)
    (hpos : ∀ m, 0 < normalizationRat m) (m : ℕ) :
    0 < integerizedPearsonNormalization v normalizationRat m := by
  unfold integerizedPearsonNormalization
  have hden : (0 : ℚ) < (kernelWeightDenominator v : ℚ) := by
    exact_mod_cast kernelWeightDenominator_pos v
  exact div_pos (hpos m) (pow_pos hden m)

/-- The normalized determinant is invariant under finite denominator clearing. -/
theorem pearson_normalizedDeterminant_integerization_invariant
    (D : PublishedPearsonParameters) (v : D.PsiB → ℚ)
    (normalizationRat : ℕ → ℚ) (m : ℕ) :
    (integerizedPearsonNormalization v normalizationRat m : ℝ) *
        pearsonDeterminant D (fun b => integerizedKernelWeight v b) m =
      (normalizationRat m : ℝ) * pearsonDeterminantRat D v m := by
  rw [integerizedPearsonNormalization,
    pearsonDeterminant_integerized_eq_commonDenominator_pow]
  have hden : ((kernelWeightDenominator v : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (kernelWeightDenominator_pos v))
  push_cast
  field_simp [hden]
  ring

/-- A rational integrality certificate transfers unchanged to integerized weights. -/
theorem integerizedPearson_integrality_of_rat
    (D : PublishedPearsonParameters) (v : D.PsiB → ℚ)
    (normalizationRat : ℕ → ℚ) (m : ℕ)
    (hInt :
      ∃ z : ℤ,
        (normalizationRat m : ℝ) * pearsonDeterminantRat D v m = (z : ℝ)) :
    ∃ z : ℤ,
      (integerizedPearsonNormalization v normalizationRat m : ℝ) *
        pearsonDeterminant D (fun b => integerizedKernelWeight v b) m = (z : ℝ) := by
  obtain ⟨z, hz⟩ := hInt
  exact ⟨z, by
    rw [pearson_normalizedDeterminant_integerization_invariant]
    exact hz⟩


/-- A nonzero rational kernel vector integerizes to a nonzero integer vector. -/
theorem exists_nonzero_integerized_kernel_coordinate
    {D : PublishedPearsonParameters} (W : EliminatingWeights D) :
    ∃ b, integerizedKernelWeight W.weight b ≠ 0 := by
  obtain ⟨b, hb⟩ := W.nonzero
  have hden : (kernelWeightDenominator W.weight : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (kernelWeightDenominator_pos W.weight))
  have hcast :
      (integerizedKernelWeight W.weight b : ℚ) ≠ 0 := by
    rw [integerizedKernelWeight_cast]
    exact mul_ne_zero hden hb
  exact ⟨b, by exact_mod_cast hcast⟩

/-- Clearing denominators preserves every irrational-row annihilation identity over ℚ. -/
theorem integerizedKernelWeight_annihilates_rat
    {D : PublishedPearsonParameters} (W : EliminatingWeights D)
    (k : D.irrationalIndices) :
    ∑ b : D.PsiB,
      (integerizedKernelWeight W.weight b : ℚ) *
        (b.1 : ℚ) ^ (2 * k.1 + 3) = 0 := by
  calc
    ∑ b : D.PsiB,
        (integerizedKernelWeight W.weight b : ℚ) *
          (b.1 : ℚ) ^ (2 * k.1 + 3)
      = ∑ b : D.PsiB,
          (kernelWeightDenominator W.weight : ℚ) *
            (W.weight b * (b.1 : ℚ) ^ (2 * k.1 + 3)) := by
              apply Finset.sum_congr rfl
              intro b hb
              rw [integerizedKernelWeight_cast]
              exact mul_assoc _ _ _
    _ = (kernelWeightDenominator W.weight : ℚ) *
          ∑ b : D.PsiB, W.weight b * (b.1 : ℚ) ^ (2 * k.1 + 3) := by
            rw [Finset.mul_sum]
    _ = 0 := by rw [W.annihilates_irrational_indices k]; simp

/-- The integerized weights also annihilate each irrational row over ℤ. -/
theorem integerizedKernelWeight_annihilates_int
    {D : PublishedPearsonParameters} (W : EliminatingWeights D)
    (k : D.irrationalIndices) :
    ∑ b : D.PsiB,
      integerizedKernelWeight W.weight b * (b.1 : ℤ) ^ (2 * k.1 + 3) = 0 := by
  have hrat := integerizedKernelWeight_annihilates_rat W k
  exact_mod_cast hrat

/-- The finite-kernel bridge, now constructed internally by rank-nullity. -/
structure EliminationWeightProvider (D : PublishedPearsonParameters) where
  weights_of_few_irrationals :
    D.irrationalIndices.card < D.PsiB.card →
      Nonempty (EliminatingWeights D)

/-- No research axiom is needed for the finite power-matrix kernel. -/
def finiteKernelEliminationWeightProvider
    (D : PublishedPearsonParameters) : EliminationWeightProvider D where
  weights_of_few_irrationals := by
    intro hcard
    obtain ⟨v, hvne, hvan⟩ :=
      exists_nonzero_rational_power_kernel D hcard
    refine ⟨⟨v, ?_, hvan⟩⟩
    by_contra h
    have hzero : ∀ b, v b = 0 := by
      intro b
      by_contra hb
      exact h ⟨b, hb⟩
    exact hvne (funext hzero)

/--
Arithmetic and analytic determinant gates for the same published Pearson
Hankel determinants. The scale is rational (not necessarily an integer),
because the published normalization includes factorial basis factors.
-/
structure PearsonDeterminantGates
    (D : PublishedPearsonParameters) (W : EliminatingWeights D) where
  admissible : ℕ → Prop
  admissible_subset :
    ∀ m, admissible m → AdmissibleHankelSize D m
  analytic_range :
    ∀ m, admissible m →
      2 * (m : ℝ) ≤
        ((D.s : ℝ) - D.B ^ 2 - 10) * (D.n : ℝ)
  normalization : ℕ → ℚ
  normalization_pos : ∀ m, 0 < normalization m
  nonvanishing_exists :
    ∃ m, admissible m ∧
      pearsonDeterminant D
        (fun b => integerizedKernelWeight W.weight b) m ≠ 0
  integer_normalization :
    ∀ m, admissible m →
      ∃ z : ℤ,
        (normalization m : ℝ) *
          pearsonDeterminant D
            (fun b => integerizedKernelWeight W.weight b) m = (z : ℝ)
  analytic_small :
    ∀ m, admissible m →
      |(normalization m : ℝ) *
        pearsonDeterminant D
          (fun b => integerizedKernelWeight W.weight b) m| < 1

/-- A nonzero integer has real absolute value at least one. -/
theorem int_abs_ge_one {z : ℤ} (hz : z ≠ 0) :
    (1 : ℝ) ≤ |(z : ℝ)| := by
  by_cases h : 0 ≤ z
  · have hz' : (1 : ℤ) ≤ z := by omega
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (z : ℝ) by exact_mod_cast h)]
    exact_mod_cast hz'
  · have hzneg : z < 0 := by omega
    have hz' : (1 : ℤ) ≤ -z := by omega
    rw [abs_of_neg (show (z : ℝ) < 0 by exact_mod_cast hzneg)]
    exact_mod_cast hz'

/-- The same nonzero determinant is an integer of absolute value at least one. -/
theorem selected_determinant_lower_bound
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (G : PearsonDeterminantGates D W) :
    ∃ m, G.admissible m ∧
      1 ≤ |(G.normalization m : ℝ) *
        pearsonDeterminant D
          (fun b => integerizedKernelWeight W.weight b) m| := by
  obtain ⟨m, hm, hdet⟩ := G.nonvanishing_exists
  obtain ⟨z, hz⟩ := G.integer_normalization m hm
  have hnorm : (G.normalization m : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (G.normalization_pos m))
  have hval :
      (G.normalization m : ℝ) *
        pearsonDeterminant D
          (fun b => integerizedKernelWeight W.weight b) m ≠ 0 :=
    mul_ne_zero hnorm hdet
  have hz0 : z ≠ 0 := by
    intro hz0
    apply hval
    rw [hz, hz0]
    simp
  refine ⟨m, hm, ?_⟩
  calc
    1 ≤ |(z : ℝ)| := int_abs_ge_one hz0
    _ = |(G.normalization m : ℝ) *
          pearsonDeterminant D
            (fun b => integerizedKernelWeight W.weight b) m| := by
      rw [← hz]

/-- Joint gate contradiction for a fixed elimination-weight vector. -/
theorem no_simultaneous_gate_closure
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (G : PearsonDeterminantGates D W) : False := by
  obtain ⟨m, hm, hlarge⟩ := selected_determinant_lower_bound D W G
  have hsmall := G.analytic_small m hm
  exact (not_lt_of_ge hlarge) hsmall

/--
The quantitative odd-zeta exclusion receiver: if the few-irrationals
hypothesis supplies elimination weights and the published Pearson
arithmetic/nonvanishing/analytic gates are instantiated for those weights,
the hypothesis is contradictory.
-/
theorem irrational_count_not_small
    (D : PublishedPearsonParameters)
    (E : EliminationWeightProvider D)
    (G : ∀ W : EliminatingWeights D, PearsonDeterminantGates D W) :
    ¬ D.irrationalIndices.card < D.PsiB.card := by
  intro hsmall
  obtain ⟨W⟩ := E.weights_of_few_irrationals hsmall
  exact no_simultaneous_gate_closure D W (G W)

/-- Consequently, the number of irrational odd-zeta values up to s is at least |Psi_B|. -/
theorem irrational_count_lower_bound
    (D : PublishedPearsonParameters)
    (E : EliminationWeightProvider D)
    (G : ∀ W : EliminatingWeights D, PearsonDeterminantGates D W) :
    D.PsiB.card ≤ D.irrationalIndices.card := by
  exact Nat.le_of_not_gt (irrational_count_not_small D E G)

/--
Combined SOLOBOLO/Pearson conditional formula. The first conjunct is the
published quantitative counting receiver; the second records the independent
canonical Hurwitz-moment Gram positivity supplied by the single named AX.
No equality between the two Hankel matrices is asserted.
-/
theorem ODD_ZETA_SOLOBOLO_PEARSON_QUANTITATIVE_FORMULA
    (AX : AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE)
    (D : PublishedPearsonParameters)
    (E : EliminationWeightProvider D)
    (G : ∀ W : EliminatingWeights D, PearsonDeterminantGates D W) :
    D.PsiB.card ≤ D.irrationalIndices.card ∧
      (∀ k n (c : Fin n → ℝ),
        0 ≤ ∑ i : Fin n, ∑ j : Fin n,
          c i * c j * oddZetaMoment k (i.val + j.val)) := by
  constructor
  · exact irrational_count_lower_bound D E G
  · intro k n c
    exact pearson_gram_quadratic_nonnegative (Classical.choice (AX k)) n c

end ZetaOdd.PearsonPublished
