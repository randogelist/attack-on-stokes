import AttackOnTPC.UniversalRHShiftedEdge
import LanglandsAssembly.PoissonLelongCore

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators
open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.TraceReceiver
open AttackOnTPC.ShiftedHausdorff
open AttackOnTPC.UniversalShiftedEdge

namespace AttackOnTPC.SignedMinorArc

/-!
The actual quarter-scale major/minor arcs of the reconstructed prime
signal. The Fourier coefficient identity and the GRH major-arc asymptotic
are explicit classical analytic premises. The strict signed minor-arc
margin is the new arithmetic frontier. No research axiom is declared
in this parameterized receiving module.
-/

/-- Exact singular series for shift two, not a decimal approximation. -/
def singularSeriesTwo : ℝ := by
  classical
  exact 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then
    1 - 1 / ((p : ℝ) - 1)^2 else 1)

/-- The selected exponent 1/3 - 1/12 = 1/4. -/
def quarterCutoff (N : ℕ) : ℕ :=
  Nat.floor ((N : ℝ) ^ (1 / 4 : ℝ))

/-- Actual circle arcs, with integer translates to handle wraparound.
For large N they are the disjoint reduced rational arcs of the
classical major-arc estimate. -/
def majorArcs (N : ℕ) : Set ℝ :=
  {α | α ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ q a : ℕ, 1 ≤ q ∧ q ≤ quarterCutoff N ∧ a < q ∧ Nat.Coprime a q ∧
      ∃ j : ℤ, |α - (a : ℝ) / (q : ℝ) - (j : ℝ)| ≤
        (quarterCutoff N : ℝ) / ((q : ℝ) * (N : ℝ))}

def minorArcs (N : ℕ) : Set ℝ :=
  Set.Icc (0 : ℝ) 1 \ majorArcs N

/-- Under ExactRatioReadout this is precisely the prime-only exponential
sum up to N, with the log(p) weight. -/
def weightedSignal (A : ℕ → ℝ) (N : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N + 1),
    ((primeGate A n * Real.log (n : ℝ) : ℝ) : ℂ) *
      Complex.exp (((2 * Real.pi * (n : ℝ) * α : ℝ) : ℂ) * Complex.I)

def circleIntegrand (A : ℕ → ℝ) (N : ℕ) (α : ℝ) : ℝ :=
  ‖weightedSignal A N α‖^2 * Real.cos (4 * Real.pi * α)

def majorContribution (A : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∫ α in majorArcs N, circleIntegrand A N α

def minorContribution (A : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∫ α in minorArcs N, circleIntegrand A N α

def weightedPair (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  pairWeight A n * (Real.log (n : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))

/-- n < N-1 is exactly n+2 <= N. The range is empty for N=0,1. -/
def weightedCorrelation (A : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N - 1), weightedPair A n

/-- Classical Fourier orthogonality and the partition of the unit
interval into major and minor arcs. Kept explicit in this work check. -/
def CircleCoefficientIdentity (A : ℕ → ℝ) : Prop :=
  ∀ N : ℕ, weightedCorrelation A N =
    majorContribution A N + minorContribution A N

/-- The selected classical GRH major-arc asymptotic, normalized by N. -/
def MajorArcAsymptotic (A : ℕ → ℝ) : Prop :=
  Tendsto (fun N : ℕ => majorContribution A N / (N : ℝ))
    atTop (𝓝 singularSeriesTwo)

/-- Cofinal strict margin, equivalent to limsup B_N/N > -S(2).
This is a signed condition, not an absolute L2 estimate. -/
def SignedMinorArcMargin (A : ℕ → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ R : ℕ, ∃ N : ℕ, R ≤ N ∧ 0 < N ∧
      -singularSeriesTwo + δ < minorContribution A N / (N : ℝ)

def PositiveLinearCorrelation (A : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ R : ℕ, ∃ N : ℕ, R ≤ N ∧ 0 < N ∧
      c * (N : ℝ) < weightedCorrelation A N

/-- A useful exact-readout invariance: all exact AHVRPNT/HVR readout
routes produce the same literal signal, independently of how their
analytic adapters are constructed. -/
theorem weightedSignal_eq_of_exact (A B : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hB : ExactRatioReadout B) (N : ℕ) :
    weightedSignal A N = weightedSignal B N := by
  classical
  funext α
  unfold weightedSignal
  apply Finset.sum_congr rfl
  intro n _
  rw [gate_eq_primeIndicator A hA n, gate_eq_primeIndicator B hB n]

theorem minorContribution_eq_of_exact (A B : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hB : ExactRatioReadout B) :
    minorContribution A = minorContribution B := by
  funext N
  unfold minorContribution circleIntegrand
  rw [weightedSignal_eq_of_exact A B hA hB N]

theorem SIGNED_MARGIN_INVARIANT_OF_EXACT_READOUT (A B : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hB : ExactRatioReadout B) :
    SignedMinorArcMargin A ↔ SignedMinorArcMargin B := by
  unfold SignedMinorArcMargin
  rw [minorContribution_eq_of_exact A B hA hB]

theorem weightedPair_nonneg (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (n : ℕ) :
    0 ≤ weightedPair A n :=
  mul_nonneg (pairWeight_bounds A hA n).1
    (mul_nonneg (Real.log_natCast_nonneg n) (Real.log_natCast_nonneg (n + 2)))

theorem weightedPair_eq_zero_of_not_twin (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) {n : ℕ} (ht : ¬ TwinAt n) :
    weightedPair A n = 0 := by
  classical
  unfold weightedPair
  rw [pairWeight_eq_gram A hA n]
  simp [gramDiagonal, ht]

def prefixBound (A : ℕ → ℝ) (R : ℕ) : ℝ :=
  ∑ n ∈ Finset.range R, weightedPair A n

/-- No twins in the tail implies a fixed, finite bound, regardless of
the size of the logarithmic weights at later coordinates. -/
theorem weightedCorrelation_bounded_of_empty_tail (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (R : ℕ)
    (hEmpty : ∀ n : ℕ, R ≤ n → ¬ TwinAt n) (N : ℕ) :
    weightedCorrelation A N ≤ prefixBound A R := by
  classical
  unfold weightedCorrelation prefixBound
  by_cases h : N - 1 ≤ R
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
      (fun n _ _ => weightedPair_nonneg A hA n)
  · have hR : R ≤ N - 1 := by omega
    have he : (∑ n ∈ Finset.range R, weightedPair A n) =
        ∑ n ∈ Finset.range (N - 1), weightedPair A n := by
      apply Finset.sum_subset (Finset.range_mono hR)
      intro n _ hn
      have hn' : R ≤ n := by
        by_contra hbad
        exact hn (Finset.mem_range.mpr (by omega))
      exact weightedPair_eq_zero_of_not_twin A hA (hEmpty n hn')
    exact he.ge

/-- The quantitative logical bridge: the major term and a strictly
positive signed minor-arc margin force positive linear growth along
a cofinal subsequence. -/
theorem POSITIVE_LINEAR_CORRELATION_OF_SIGNED_MARGIN (A : ℕ → ℝ)
    (hCircle : CircleCoefficientIdentity A) (hMajor : MajorArcAsymptotic A)
    (hMinor : SignedMinorArcMargin A) : PositiveLinearCorrelation A := by
  obtain ⟨δ, hδ, hm⟩ := hMinor
  have he : ∀ᶠ N : ℕ in atTop,
      singularSeriesTwo - δ / 2 < majorContribution A N / (N : ℝ) :=
    (tendsto_order.1 hMajor).1 _ (by linarith)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp he
  refine ⟨δ / 2, by positivity, ?_⟩
  intro R
  obtain ⟨N, hN, hp, hminor⟩ := hm (max R N0)
  have hmajor := hN0 N ((le_max_right R N0).trans hN)
  have hsum : δ / 2 < weightedCorrelation A N / (N : ℝ) := by
    rw [hCircle N, add_div]
    linarith
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hp
  exact ⟨N, (le_max_left R N0).trans hN, hp, (lt_div_iff₀ hNp).mp hsum⟩

theorem TPC_OF_POSITIVE_LINEAR_CORRELATION (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hGrowth : PositiveLinearCorrelation A) :
    TwinPrimeConjecture := by
  classical
  obtain ⟨c, hc, hg⟩ := hGrowth
  intro R
  by_contra hnone
  have hEmpty : ∀ n : ℕ, R ≤ n → ¬ TwinAt n :=
    fun n hn ht => hnone ⟨n, hn, ht⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (prefixBound A R / c)
  obtain ⟨N, hKN, _, hN⟩ := hg K
  have hKN' : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKN
  have hbig : prefixBound A R < (N : ℝ) * c :=
    (div_lt_iff₀ hc).mp (hK.trans_le hKN')
  have hcontr : prefixBound A R < weightedCorrelation A N := calc
    _ < (N : ℝ) * c := hbig
    _ = c * (N : ℝ) := mul_comm _ _
    _ < _ := hN
  exact (not_lt_of_ge (weightedCorrelation_bounded_of_empty_tail A hA R hEmpty N)) hcontr

theorem TPC_OF_SIGNED_MINOR_ARC_MARGIN (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hCircle : CircleCoefficientIdentity A)
    (hMajor : MajorArcAsymptotic A) (hMinor : SignedMinorArcMargin A) :
    TwinPrimeConjecture :=
  TPC_OF_POSITIVE_LINEAR_CORRELATION A hA
    (POSITIVE_LINEAR_CORRELATION_OF_SIGNED_MARGIN A hCircle hMajor hMinor)

theorem SIGNED_MINOR_ARC_TO_HVR_HXY_TPC (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hCircle : CircleCoefficientIdentity A)
    (hMajor : MajorArcAsymptotic A) (hMinor : SignedMinorArcMargin A) :
    EdgeSaturation A ∧ HXY.HXYClosure A ∧ GPTailFloor ∧
      GGHTailSaturation ∧ TwinPrimeConjecture := by
  have ht := TPC_OF_SIGNED_MINOR_ARC_MARGIN A hA hCircle hMajor hMinor
  have he := EDGE_SATURATION_OF_TPC A hA ht
  exact ⟨he, SHIFTED_EDGE_GP_GGH_HXY_TPC A hA he⟩

/-- Principal zeta coverage alone is insufficient for the GRH major-arc
input: this adapter covers every actual primitive Dirichlet character. -/
def PrimitiveDirichletCoverage (U : UniversalCompletedLFamily) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∃ D : U.Object, ∀ ρ : ℂ,
      0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction χ ρ = 0 →
      U.nontrivialZero D ρ

theorem UNIVERSAL_RH_TO_ACTUAL_DIRICHLET_GRH (U : UniversalCompletedLFamily)
    (C : PrimitiveDirichletCoverage U) (hURH : UNIVERSAL_RH_PLUS U) :
    PoissonLelong.PrimitiveDirichletGRH := by
  intro q hq χ hp ρ hlo hhi hz
  obtain ⟨D, hD⟩ := C q χ hp
  exact hURH D ρ (hD ρ hlo hhi hz)

/-- Classical analytic plumbing, explicitly separate from the new
arithmetic axiom. No edge-saturation or TPC field occurs here. -/
structure ClassicalArcProviders : Prop where
  cutoff : PrincipalAnchorCutoff
  abel_of_RH : PrincipalStripRH → PrincipalAbelLimit
  circle_identity : CircleCoefficientIdentity actualReadout
  major_of_GRH : PoissonLelong.PrimitiveDirichletGRH →
    ExactRatioReadout actualReadout → MajorArcAsymptotic actualReadout

/-- This premise is the outstanding signed bound for the actual
critical-zero Abel readout. Exactness identifies it with the Weil
route whenever that route's analytic providers have been supplied. -/
def ActualSignedMinorArcProvider : Prop :=
  PoissonLelong.PrimitiveDirichletGRH →
    ExactRatioReadout actualReadout → SignedMinorArcMargin actualReadout

/-- Reuse the exact previously compiled UniversalEdgeConclusions.
The AHVRPNT hypothesis constructs the ordered arithmetic anchor;
the new minor-arc input supplies the missing two-point growth. -/
theorem UNIVERSAL_RH_AHVRPNT_SIGNED_MINOR_ARC_CLOSURE
    (U : UniversalCompletedLFamily) (C : PrincipalCoverage U)
    (D : PrimitiveDirichletCoverage U) (hURH : UNIVERSAL_RH_PLUS U)
    (hAHVR : AHVRPNT_UNCONDITIONAL) (P : ClassicalArcProviders)
    (hMinor : ActualSignedMinorArcProvider) : UniversalEdgeConclusions := by
  have hRH := universal_to_principal U C hURH
  have hGRH := UNIVERSAL_RH_TO_ACTUAL_DIRICHLET_GRH U D hURH
  have hA := actualReadout_exact (P.abel_of_RH hRH)
  have h := SIGNED_MINOR_ARC_TO_HVR_HXY_TPC actualReadout hA
    P.circle_identity (P.major_of_GRH hGRH hA) (hMinor hGRH hA)
  exact ⟨arithmeticAnchor hAHVR P.cutoff, rfl, hA,
    shiftedMeasure_probability actualReadout hA, h⟩

end AttackOnTPC.SignedMinorArc
