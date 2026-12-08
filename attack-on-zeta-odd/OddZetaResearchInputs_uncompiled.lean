import PearsonPublishedFunctional_uncompiled

/-!
# TRANS_61 — RE research-input layer for odd-zeta irrationality [UNCOMPILED]

All RE_* names below are explicit proposition-valued research interfaces.
They are NOT Lean global axiom declarations. They must be supplied as
arguments to a closure theorem, or later discharged by cited/formal proofs.

The accepted SOLOBOLO input remains
AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE. The published Pearson functional remains a
separate signed-progression construction. No Gram identification between
them is assumed here.

Finite-dimensional kernel elimination is intentionally NOT an RE input:
it is ordinary linear algebra and is registered as an internal theorem target.
-/

noncomputable section
open scoped BigOperators

namespace ZetaOdd.Research

open ZetaOdd.SOLOBOLO
open ZetaOdd.PearsonPublished

/-- Admissible sizes and normalization data for one determinant family. -/
structure PearsonDeterminantScale
    (D : PublishedPearsonParameters) (W : EliminatingWeights D) where
  admissible : ℕ → Prop
  admissible_subset :
    ∀ m, admissible m → AdmissibleHankelSize D m
  analytic_range :
    ∀ m, admissible m →
      2 * (m : ℝ) ≤
        ((D.s : ℝ) - D.B ^ 2 - 10) * (D.n : ℝ)
  normalizationRat : ℕ → ℚ
  normalizationRat_pos : ∀ m, 0 < normalizationRat m

/-- RE-01: at least one admissible Pearson Hankel determinant is nonzero. -/
def RE_PEARSON_NONVANISHING
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (S : PearsonDeterminantScale D W) : Prop :=
  ∃ m, S.admissible m ∧
    pearsonDeterminant D (fun b => integerizedKernelWeight W.weight b) m ≠ 0

/--
RE-02: rational normalization clears every admissible Pearson determinant
to an integer, once the elimination-weight hypothesis has been imposed.
-/
def RE_PEARSON_ARITHMETIC_INTEGRALITY
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (S : PearsonDeterminantScale D W) : Prop :=
  ∀ m, S.admissible m →
    ∃ z : ℤ,
      (S.normalizationRat m : ℝ) *
        pearsonDeterminant D
          (fun b => integerizedKernelWeight W.weight b) m = (z : ℝ)

/-- RE-03: the same normalized determinants are analytically smaller than one. -/
def RE_PEARSON_ANALYTIC_SMALLNESS
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (S : PearsonDeterminantScale D W) : Prop :=
  ∀ m, S.admissible m →
    |(S.normalizationRat m : ℝ) *
      pearsonDeterminant D
        (fun b => integerizedKernelWeight W.weight b) m| < 1

/--
Transport the rational-weight Pearson research gates to the integer-weight
Pearson determinant. The common denominator contributes exactly D(v)^m to
the determinant, so dividing the normalization by D(v)^m leaves the
normalized determinant unchanged.
-/
def determinantGatesOfRE
    (D : PublishedPearsonParameters) (W : EliminatingWeights D)
    (S : PearsonDeterminantScale D W)
    (hN : RE_PEARSON_NONVANISHING D W S)
    (hI : RE_PEARSON_ARITHMETIC_INTEGRALITY D W S)
    (hA : RE_PEARSON_ANALYTIC_SMALLNESS D W S) :
    PearsonDeterminantGates D W := by
  refine
    { admissible := S.admissible
      admissible_subset := S.admissible_subset
      analytic_range := S.analytic_range
      normalization := integerizedPearsonNormalization W.weight S.normalizationRat
      normalization_pos := integerizedPearsonNormalization_pos
        W.weight S.normalizationRat S.normalizationRat_pos
      nonvanishing_exists := ?_
      integer_normalization := ?_
      analytic_small := ?_ }
  · obtain ⟨m, hm, hdet⟩ := hN
    have hden : ((kernelWeightDenominator W.weight : ℚ) : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (kernelWeightDenominator_pos W.weight))
    have hpow : (kernelWeightDenominator W.weight : ℝ) ^ m ≠ 0 :=
      pow_ne_zero m hden
    refine ⟨m, hm, ?_⟩
    rw [pearsonDeterminant_integerized_eq_commonDenominator_pow]
    exact mul_ne_zero hpow hdet
  · intro m hm
    exact integerizedPearson_integrality_of_rat D W.weight
      S.normalizationRat m (hI m hm)
  · intro m hm
    rw [pearson_normalizedDeterminant_integerization_invariant]
    exact hA m hm

/--
RE-04: absolute convergence of the actual weighted progression series.
This is separate from the formal definition using tsum: it certifies that
the source functional is represented by its intended convergent series.
-/
def RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE
    (D : PublishedPearsonParameters) (W : EliminatingWeights D) : Prop :=
  Nonempty
    (PearsonSeriesConvergence D
      (fun b => integerizedKernelWeight W.weight b))

/--
Finite parameter selections supplied by the Pearson construction. The
function lowerCount records the certified lower bound for |Psi_B|.
The asymptotic behavior of this function is a separate research input below.
-/
structure PearsonParameterFamily where
  threshold : ℕ
  lowerCount : ℕ → ℕ
  parameters :
    ∀ s : ℕ, threshold < s → s % 2 = 1 →
      PublishedPearsonParameters
  parameters_weight :
    ∀ (s : ℕ) (hs : threshold < s) (ho : s % 2 = 1),
      (parameters s hs ho).s = s
  lowerCount_le_PsiB :
    ∀ (s : ℕ) (hs : threshold < s) (ho : s % 2 = 1),
      lowerCount s ≤ (parameters s hs ho).PsiB.card
  lowerCount_unbounded :
    ∀ M : ℕ, ∃ s : ℕ, threshold < s ∧ s % 2 = 1 ∧
      M ≤ lowerCount s

/-- RE-05: existence of a cofinal family of admissible Pearson parameters. -/
def RE_PEARSON_PARAMETER_FAMILY : Prop :=
  Nonempty PearsonParameterFamily

/--
RE-06: quantitative cardinality estimate for the prime/dilation set Psi_B.
This is stated independently of the determinant argument so that the
arithmetic count and the parameter-density estimate can be audited separately.
-/
def RE_PEARSON_CARDINALITY_ASYMPTOTIC
    (F : PearsonParameterFamily) (profile : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ∀ hs : F.threshold < s, ∀ ho : s % 2 = 1,
        (c - ε) * profile s ≤
          (((F.parameters s hs ho).PsiB.card : ℕ) : ℝ)

/--
The finite integer-kernel step is discharged internally by
`finiteKernelEliminationWeightProvider` in the Pearson source module.
It is ordinary finite-dimensional linear algebra, not an RE input.
-/

/--
All research-dependent inputs for one selected Pearson parameter instance.
The finite rational power-kernel vector is constructed internally by
rank-nullity in the published Pearson module; it is not an RE input.
-/
structure PearsonResearchInstance
    (D : PublishedPearsonParameters) where
  series_convergence :
    ∀ W : EliminatingWeights D,
      RE_PEARSON_SERIES_ABSOLUTE_CONVERGENCE D W
  scale : ∀ W : EliminatingWeights D, PearsonDeterminantScale D W
  nonvanishing :
    ∀ W : EliminatingWeights D,
      RE_PEARSON_NONVANISHING D W (scale W)
  arithmetic_integrality :
    ∀ W : EliminatingWeights D,
      RE_PEARSON_ARITHMETIC_INTEGRALITY D W (scale W)
  analytic_smallness :
    ∀ W : EliminatingWeights D,
      RE_PEARSON_ANALYTIC_SMALLNESS D W (scale W)

/-- Convert a research instance to the existing conditional Pearson gates. -/
def PearsonResearchInstance.gates
    {D : PublishedPearsonParameters} (R : PearsonResearchInstance D)
    (W : EliminatingWeights D) : PearsonDeterminantGates D W :=
  determinantGatesOfRE D W (R.scale W)
    (R.nonvanishing W) (R.arithmetic_integrality W) (R.analytic_smallness W)

/--
RE-07: the full research program supplies a parameter family and a research
instance for every sufficiently large odd weight.
-/
structure OddZetaPearsonResearchProgram where
  family : PearsonParameterFamily
  instanceFor :
    ∀ (s : ℕ) (hs : family.threshold < s) (ho : s % 2 = 1),
      PearsonResearchInstance (family.parameters s hs ho)

/-- Conditional count for one research-parameter instance. -/
theorem conditional_count_at_parameter
    (D : PublishedPearsonParameters) (R : PearsonResearchInstance D) :
    D.PsiB.card ≤ D.irrationalIndices.card := by
  exact irrational_count_lower_bound D
    (finiteKernelEliminationWeightProvider D)
    (fun W => R.gates W)

/-- Transfer the research lower bound for |Psi_B| to the irrationality count. -/
theorem conditional_parameter_count
    (R : OddZetaPearsonResearchProgram)
    (s : ℕ) (hs : R.family.threshold < s) (ho : s % 2 = 1) :
    R.family.lowerCount s ≤
      (R.family.parameters s hs ho).irrationalIndices.card := by
  calc
    R.family.lowerCount s
        ≤ (R.family.parameters s hs ho).PsiB.card :=
      R.family.lowerCount_le_PsiB s hs ho
    _ ≤ (R.family.parameters s hs ho).irrationalIndices.card :=
      conditional_count_at_parameter
        (R.family.parameters s hs ho) (R.instanceFor s hs ho)

/-- The research package yields unboundedly many distinct irrational odd weights. -/
theorem conditional_cofinal_irrationality_count
    (R : OddZetaPearsonResearchProgram) :
    ∀ M : ℕ, ∃ s : ℕ, ∃ hs : R.family.threshold < s,
      ∃ ho : s % 2 = 1,
        M ≤ (R.family.parameters s hs ho).irrationalIndices.card := by
  intro M
  obtain ⟨s, hs, ho, hM⟩ := R.family.lowerCount_unbounded M
  exact ⟨s, hs, ho, le_trans hM (conditional_parameter_count R s hs ho)⟩

/--
The optional quantitative research statement: once a profile is supplied
(e.g. sqrt(s*log(log s)/log s)), a lower bound for |Psi_B| transfers unchanged
to the irrationality count.
-/
theorem conditional_profile_bound
    (R : OddZetaPearsonResearchProgram)
    (profile : ℕ → ℝ) (c ε : ℝ)
    (hε : 0 < ε)
    (hScale : RE_PEARSON_CARDINALITY_ASYMPTOTIC R.family profile c) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ∀ hs : R.family.threshold < s, ∀ ho : s % 2 = 1,
        (c - ε) * profile s ≤
          (((R.family.parameters s hs ho).irrationalIndices.card : ℕ) : ℝ) := by
  obtain ⟨s₀, hs₀⟩ := hScale ε hε
  refine ⟨s₀, ?_⟩
  intro s hlarge hs ho
  have hPsi := hs₀ s hlarge hs ho
  have hCount :=
    conditional_count_at_parameter
      (R.family.parameters s hs ho) (R.instanceFor s hs ho)
  exact le_trans hPsi (by exact_mod_cast hCount)

/-- The arithmetic irrationality closure needs the Pearson RE package only. -/
theorem ODD_ZETA_PEARSON_RE_IRRATIONALITY_CLOSURE
    (R : OddZetaPearsonResearchProgram) :
    ∀ M : ℕ, ∃ s : ℕ, ∃ hs : R.family.threshold < s,
      ∃ ho : s % 2 = 1,
        M ≤ (R.family.parameters s hs ho).irrationalIndices.card :=
  conditional_cofinal_irrationality_count R

/--
Combined conditional closure: the accepted SOLOBOLO AX supplies the canonical
Hurwitz Gram geometry, while the independent Pearson research program supplies
the published arithmetic irrationality count. No identification of the two
Hankel matrices is assumed.
-/
theorem ODD_ZETA_RE_RESEARCH_CONDITIONAL_CLOSURE
    (AX : AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE)
    (R : OddZetaPearsonResearchProgram) :
    (∀ k n (c : Fin n → ℝ),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        c i * c j * oddZetaMoment k (i.val + j.val)) ∧
    (∀ M : ℕ, ∃ s : ℕ, ∃ hs : R.family.threshold < s,
      ∃ ho : s % 2 = 1,
        M ≤ (R.family.parameters s hs ho).irrationalIndices.card) := by
  constructor
  · intro k n c
    exact pearson_gram_quadratic_nonnegative (Classical.choice (AX k)) n c
  · exact conditional_cofinal_irrationality_count R

/-- The source-specific 2.78 quantitative cardinality input. -/
def RE_PEARSON_2_78_ASYMPTOTIC_CARDINALITY
    (F : PearsonParameterFamily) (profile : ℕ → ℝ) : Prop :=
  RE_PEARSON_CARDINALITY_ASYMPTOTIC F profile ((278 : ℝ) / 100)

/-- Expose the absolute convergence field for one actual progression summand. -/
theorem PearsonResearchInstance.progression_summable
    {D : PublishedPearsonParameters} (R : PearsonResearchInstance D)
    (W : EliminatingWeights D) (P : Polynomial ℝ)
    (hP : NAdmissible D P) (b : ℕ) (hb : b ∈ D.PsiB)
    (j : ℕ) (hj : j ∈ Finset.Icc 1 b) :
    Summable (fun ν : ℕ =>
      |Rn D ((ν : ℝ) + (j : ℝ) / (b : ℝ)) *
        symmetrizedPolynomialValue D P
          ((ν : ℝ) + (j : ℝ) / (b : ℝ))|) := by
  exact (Classical.choice (R.series_convergence W)).summable P hP b hb j hj

/-- Transfer the paper's 2.78-epsilon profile to the odd-zeta irrationality count. -/
theorem conditional_2_78_profile_bound
    (R : OddZetaPearsonResearchProgram)
    (profile : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hScale : RE_PEARSON_2_78_ASYMPTOTIC_CARDINALITY R.family profile) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s →
      ∀ hs : R.family.threshold < s, ∀ ho : s % 2 = 1,
        (((278 : ℝ) / 100) - ε) * profile s ≤
          (((R.family.parameters s hs ho).irrationalIndices.card : ℕ) : ℝ) := by
  exact conditional_profile_bound R profile ((278 : ℝ) / 100) ε hε hScale

end ZetaOdd.Research
