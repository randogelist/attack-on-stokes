import MasterPackage.AHVRTwoPointPairBridgeV35_uncompiled
import AttackOnTPC.WeilKernel
import AttackOnTPC.SignedMinorArcCore

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilTwoPointGramV36

open LiteralPairGramV35
open AHVRTwoPointPairBridgeV35
open ArithmeticSpecialisations
open AffinePrimePowerStrippingV31
open AffinePrimePowerNativeBoundV32
open AffineSingularSeriesPositivityV33
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver
open LanglandsAssembly.AHVRPNTSharpCutoff

/-!
# V36: literal Weil spectral two-point Gram

The existing sinc-square fixed-test explicit-formula receiver reconstructs
each individual Mangoldt ratio. Multiplying two reconstructed coefficients
and summing over a fixed finite window is continuous. This gives an exact
ordered-limit two-point Gram with no new reconstruction premise.

The growing arithmetic cutoff X is taken ONLY after both reconstruction
limits, not simultaneously. The spectral two-point growth law is still an
open input; neither RH nor AHVRPNT is claimed to supply it.

The gap-two positive cofinal margin is sufficient, and is weaker as a
requirement than a full normalized correlation limit to a positive constant.
No strict separation between those two arithmetic conjectures is claimed.
All declarations are uncompiled source candidates.
-/

/-- Remove the normalization used by the existing exact ratio receiver. -/
def readoutCoeff (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  A n * Real.log (n : ℝ)

theorem readoutCoeff_eq_mangoldt
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (n : ℕ) :
    readoutCoeff A n = ArithmeticFunction.vonMangoldt n := by
  by_cases hn : 2 ≤ n
  · have hl : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    unfold readoutCoeff
    rw [hA n hn, AttackOnTPC.QuarterGap.ratio, div_mul_cancel₀ _ hl.ne']
  · rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
      simp [readoutCoeff, ArithmeticFunction.vonMangoldt_apply_one]

/-- The actual two-point Gram formed from the supplied coefficient sequence. -/
def readoutGram (A : ℕ → ℝ) (X i j : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 X, readoutCoeff A (n+i) *
    readoutCoeff A (n+j)) / (X : ℝ)

theorem READOUT_GRAM_EQ_LITERAL_GRAM
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (X i j : ℕ) :
    readoutGram A X i j = pairGramEntry X i j := by
  unfold readoutGram pairGramEntry
  simp only [readoutCoeff_eq_mangoldt A hA]

/-- Finite Gram continuity holds at a fixed window and two fixed translates. -/
theorem readoutGram_tendsto
    {u : ℕ → ℕ → ℝ} {A : ℕ → ℝ}
    (h : ∀ n : ℕ, Tendsto (fun r : ℕ => u r n) atTop (𝓝 (A n)))
    (X i j : ℕ) :
    Tendsto (fun r : ℕ => readoutGram (u r) X i j)
      atTop (𝓝 (readoutGram A X i j)) := by
  unfold readoutGram
  apply Filter.Tendsto.div_const
  apply tendsto_finsetSum
  intro n _hn
  unfold readoutCoeff
  exact ((h (n+i)).mul tendsto_const_nhds).mul
    ((h (n+j)).mul tendsto_const_nhds)

/-- Literal finite arithmetic stage of the existing AHVRPNT reconstruction. -/
def finiteWeilGram (M L X i j : ℕ) : ℝ :=
  readoutGram (finiteReadout M L) X i j

def middleWeilGram (M X i j : ℕ) : ℝ :=
  readoutGram (middleReadout M) X i j

def spectralWeilGram (X i j : ℕ) : ℝ :=
  readoutGram weilReadout X i j

theorem AHVRPNT_WEIL_GRAM_INNER
    (hAHVR : AHVRPNT_UNCONDITIONAL) (M X i j : ℕ) :
    Tendsto (fun L : ℕ => finiteWeilGram M L X i j)
      atTop (𝓝 (middleWeilGram M X i j)) :=
  readoutGram_tendsto (AHVRPNT_WEIL_INNER_LIMIT hAHVR M) X i j

theorem AHVRPNT_WEIL_GRAM_OUTER
    (hS : ZeroKernelSummable) (X i j : ℕ) :
    Tendsto (fun M : ℕ => middleWeilGram M X i j)
      atTop (𝓝 (spectralWeilGram X i j)) :=
  readoutGram_tendsto (WEIL_READOUT_OUTER_LIMIT hS) X i j

/-- Exact literal spectral readout under the existing Weil formula premises. -/
theorem WEIL_GRAM_EQ_MANGOLDT_GRAM
    (hW : WeilBandFormula) (hRH : PrincipalStripRH) (X i j : ℕ) :
    spectralWeilGram X i j = pairGramEntry X i j :=
  READOUT_GRAM_EQ_LITERAL_GRAM weilReadout
    (WEIL_EXACT_RATIO_READOUT hW hRH) X i j

/-- This predicate asserts genuinely ordered limits, rather than a simultaneous
    diagonal limit or a bare existential value. -/
def OrderedWeilGramLimit (X i j : ℕ) (v : ℝ) : Prop :=
  ∃ B : ℕ → ℝ,
    (∀ M : ℕ, Tendsto (fun L : ℕ => finiteWeilGram M L X i j)
      atTop (𝓝 (B M))) ∧
    Tendsto B atTop (𝓝 v)

/-- Exact and unique double-limit identification at every finite Gram entry. -/
theorem ORDERED_WEIL_GRAM_IFF_LITERAL
    (hAHVR : AHVRPNT_UNCONDITIONAL) (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (X i j : ℕ) (v : ℝ) :
    OrderedWeilGramLimit X i j v ↔ v = pairGramEntry X i j := by
  constructor
  · rintro ⟨B, hi, ho⟩
    have he : B = fun M => middleWeilGram M X i j := by
      funext M
      exact tendsto_nhds_unique (hi M)
        (AHVRPNT_WEIL_GRAM_INNER hAHVR M X i j)
    rw [he] at ho
    exact (tendsto_nhds_unique ho
      (AHVRPNT_WEIL_GRAM_OUTER hS X i j)).trans
        (WEIL_GRAM_EQ_MANGOLDT_GRAM hW hRH X i j)
  · intro hv
    refine ⟨fun M => middleWeilGram M X i j,
      fun M => AHVRPNT_WEIL_GRAM_INNER hAHVR M X i j, ?_⟩
    rw [hv, ← WEIL_GRAM_EQ_MANGOLDT_GRAM hW hRH X i j]
    exact AHVRPNT_WEIL_GRAM_OUTER hS X i j

/-- The exact ordered limits give a finite approximation certificate for
    every prescribed precision, with the inner cutoff allowed to depend
    on the fixed outer cutoff. This provides no uniform rate in X. -/
theorem WEIL_GRAM_ORDERED_APPROXIMATION
    (hAHVR : AHVRPNT_UNCONDITIONAL) (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (X i j : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        |finiteWeilGram M L X i j - pairGramEntry X i j| < ε := by
  have hh : 0 < ε/2 := by linarith
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp
    (AHVRPNT_WEIL_GRAM_OUTER hS X i j)) (ε/2) hh
  refine ⟨M₀, ?_⟩
  intro M hM
  obtain ⟨L₀, hL₀⟩ := (Metric.tendsto_atTop.mp
    (AHVRPNT_WEIL_GRAM_INNER hAHVR M X i j)) (ε/2) hh
  refine ⟨L₀, ?_⟩
  intro L hL
  have hi := hL₀ L hL
  have ho := hM₀ M hM
  rw [Real.dist_eq] at hi ho
  rw [WEIL_GRAM_EQ_MANGOLDT_GRAM hW hRH X i j] at ho
  calc
    _ ≤ |finiteWeilGram M L X i j - middleWeilGram M X i j| +
        |middleWeilGram M X i j - pairGramEntry X i j| := by
      rw [show finiteWeilGram M L X i j - pairGramEntry X i j =
        (finiteWeilGram M L X i j - middleWeilGram M X i j) +
        (middleWeilGram M X i j - pairGramEntry X i j) by ring]
      exact abs_add_le _ _
    _ < ε := by linarith

/-- The literal gap-d spectral pair law. This is the growing-window frontier. -/
def WeilPairLaw (d : ℕ) : Prop :=
  Tendsto (fun X : ℕ => spectralWeilGram X 0 d)
    atTop (𝓝 (pairSingularConstant d))

theorem WEIL_PAIR_LAW_IFF_LITERAL_PAIR_LAW
    (hW : WeilBandFormula) (hRH : PrincipalStripRH) (d : ℕ) :
    WeilPairLaw d ↔ LiteralPairLaw d := by
  have he : (fun X : ℕ => spectralWeilGram X 0 d) =
      fun X : ℕ => pairWeightedMass d X / (X : ℝ) := by
    funext X
    rw [WEIL_GRAM_EQ_MANGOLDT_GRAM hW hRH X 0 d, pairGramEntry_zero_eq]
  unfold WeilPairLaw LiteralPairLaw
  rw [he]

/-- Exact realization of the previously abstract gap-two curvature receiver,
    when the literal Weil two-point asymptotic is supplied. -/
theorem WEIL_TWIN_PAIR_LAW_IFF_LITERAL_CURVATURE
    (hW : WeilBandFormula) (hRH : PrincipalStripRH) :
    WeilPairLaw 2 ↔ LiteralCurvatureLaw 2 :=
  (WEIL_PAIR_LAW_IFF_LITERAL_PAIR_LAW hW hRH 2).trans
    (LITERAL_CURVATURE_IFF_PAIR_LAW 2 (by decide)).symm

theorem WEIL_TWIN_PAIR_LAW_TO_TPC
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (h : WeilPairLaw 2) : AttackOnTPC.TwinPrimeConjecture :=
  LITERAL_TWIN_PAIR_LAW_TO_TPC
    ((WEIL_PAIR_LAW_IFF_LITERAL_PAIR_LAW hW hRH 2).mp h)

/-- A positive cofinal normalized lower margin, not an asserted limit. -/
def CofinalPositive (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ R : ℕ, ∃ X : ℕ, R ≤ X ∧ 0 < X ∧ c < f X

theorem cofinalPositive_of_positive_limit
    {f : ℕ → ℝ} {s : ℝ} (hs : 0 < s)
    (h : Tendsto f atTop (𝓝 s)) : CofinalPositive f := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_order.1 h).1 (s/2) (by linarith))
  refine ⟨s/2, by positivity, ?_⟩
  intro R
  let X := max R (max K 1)
  exact ⟨X, le_max_left _ _,
    lt_of_lt_of_le Nat.zero_lt_one
      ((le_max_right K 1).trans (le_max_right R _)),
    hK X ((le_max_left K 1).trans (le_max_right R _))⟩

/-- Positive margins survive a vanishing normalized error. -/
theorem cofinalPositive_of_vanishing_difference
    {f g : ℕ → ℝ} (h : CofinalPositive f)
    (hErr : Tendsto (fun X : ℕ => f X - g X) atTop (𝓝 0)) :
    CofinalPositive g := by
  obtain ⟨c, hc, hg⟩ := h
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    ((tendsto_order.1 hErr).2 (c/2) (by linarith))
  refine ⟨c/2, by positivity, ?_⟩
  intro R
  obtain ⟨X, hX, hXp, hF⟩ := hg (max K R)
  have he := hK X ((le_max_left K R).trans hX)
  exact ⟨X, (le_max_right K R).trans hX, hXp, by linarith⟩

/-- Literal higher-prime-power error, with the actual V35 cutoff. -/
theorem PAIR_LOG_MASS_NORMALIZED_ERROR_VANISHES
    (d : ℕ) (hd : 0 < d) (he : 2 ∣ d) :
    Tendsto (fun X : ℕ => pairWeightedMass d X / (X : ℝ) -
        pairPrimeLogMass d X / (X : ℝ)) atTop (𝓝 0) := by
  let S := (pairPattern d).toAffineSystem
  have hEq : (fun X : ℕ => pairWeightedMass d X / (X : ℝ) -
        pairPrimeLogMass d X / (X : ℝ)) =
      (fun X : ℕ => affinePrimePowerContamination S 1 X / (X : ℝ)) := by
    funext X
    rw [← pair_weightedCorrelation_eq d X hd, ← pair_primePatternMass_eq d X hd]
    change affineTailWeightedMass S 1 X / (X : ℝ) -
      affinePrimePatternMass S 1 X / (X : ℝ) = _
    rw [affineTailWeightedMass_decomposition S 1 X, add_div]
    ring
  rw [hEq]
  exact NATIVE_AFFINE_CONTAMINATION_VANISHES S (pair_eligible_even d he).2.1

/-- The spectral positive-margin frontier at the distinguished twin gap. -/
def WeilTwinPositiveMargin : Prop :=
  CofinalPositive (fun X : ℕ => spectralWeilGram X 0 2)

theorem WEIL_TWIN_ASYMPTOTIC_TO_POSITIVE_MARGIN
    (h : WeilPairLaw 2) : WeilTwinPositiveMargin :=
  cofinalPositive_of_positive_limit TWIN_SINGULAR_SERIES_POS h

/-- The normalized margin needs only a strict positive limsup, not HL asymptotics. -/
theorem WEIL_TWIN_MARGIN_TO_PRIME_LOG_MARGIN
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (h : WeilTwinPositiveMargin) :
    CofinalPositive (fun X : ℕ => pairPrimeLogMass 2 X / (X : ℝ)) := by
  apply cofinalPositive_of_vanishing_difference h
  have he : (fun X : ℕ => spectralWeilGram X 0 2 -
      pairPrimeLogMass 2 X / (X : ℝ)) =
    (fun X : ℕ => pairWeightedMass 2 X / (X : ℝ) -
      pairPrimeLogMass 2 X / (X : ℝ)) := by
    funext X
    rw [WEIL_GRAM_EQ_MANGOLDT_GRAM hW hRH X 0 2, pairGramEntry_zero_eq]
  rw [he]
  exact PAIR_LOG_MASS_NORMALIZED_ERROR_VANISHES 2 (by decide) (by decide)

/-- Identify the existing TPC package's end-cutoff log mass with the
    start-cutoff log mass used by the new pair Gram. -/
theorem SIGNED_ARC_CORRELATION_EQ_PAIR_LOG_MASS
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (X : ℕ) :
    AttackOnTPC.SignedMinorArc.weightedCorrelation A (X+2) =
      pairPrimeLogMass 2 X := by
  classical
  have hr : X+2-1 = X+1 := by omega
  unfold AttackOnTPC.SignedMinorArc.weightedCorrelation pairPrimeLogMass
  rw [hr]
  have hterm (n : ℕ) :
      AttackOnTPC.SignedMinorArc.weightedPair A n =
        if pairPrimeAt 2 n then
          Real.log (n : ℝ) * Real.log (n+2 : ℕ) else 0 := by
    unfold AttackOnTPC.SignedMinorArc.weightedPair
    rw [pairWeight_eq_gram A hA n]
    by_cases hn : pairPrimeAt 2 n
    · have ht : AttackOnTPC.TwinAt n := hn
      simp [AttackOnTPC.gramDiagonal, ht, hn]
    · have ht : ¬ AttackOnTPC.TwinAt n := hn
      simp [AttackOnTPC.gramDiagonal, ht, hn]
  have hsub : Finset.Icc 1 X ⊆ Finset.range (X+1) := by
    intro n hn
    exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hn).2; omega)
  calc
    _ = ∑ n ∈ Finset.Icc 1 X,
        AttackOnTPC.SignedMinorArc.weightedPair A n := by
      symm
      apply Finset.sum_subset hsub
      intro n hn hnot
      have hzero : n = 0 := by
        have hlt := Finset.mem_range.mp hn
        by_contra hne
        exact hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      subst n
      simp [hterm, pairPrimeAt, Nat.not_prime_zero]
    _ = _ := Finset.sum_congr rfl (fun n _ => hterm n)

/-- Use the existing TPC package's finite empty-tail receiver. -/
theorem PRIME_LOG_MARGIN_TO_TPC
    (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (h : CofinalPositive (fun X : ℕ => pairPrimeLogMass 2 X / (X : ℝ))) :
    AttackOnTPC.TwinPrimeConjecture := by
  apply AttackOnTPC.SignedMinorArc.TPC_OF_POSITIVE_LINEAR_CORRELATION A hA
  obtain ⟨c, hc, hg⟩ := h
  refine ⟨c/2, by positivity, ?_⟩
  intro R
  obtain ⟨X, hX, hXp, hmass⟩ := hg (max R 2)
  have hR : R ≤ X := (le_max_left R 2).trans hX
  have hx2 : 2 ≤ X := (le_max_right R 2).trans hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast hXp
  have hx2r : (2 : ℝ) ≤ X := by exact_mod_cast hx2
  have hmass' := (lt_div_iff₀ hx).mp hmass
  refine ⟨X+2, by omega, by omega, ?_⟩
  rw [SIGNED_ARC_CORRELATION_EQ_PAIR_LOG_MASS A hA X]
  push_cast
  have hle : c/2 * ((X : ℝ)+2) ≤ c*(X : ℝ) := by
    nlinarith [mul_nonneg hc.le (show 0 ≤ (X : ℝ)-2 by linarith)]
  exact hle.trans_lt hmass'

/-- The actual spectral two-point margin gives TPC with the existing
    explicit formula, without assuming the full gap-two asymptotic. -/
theorem WEIL_TWIN_POSITIVE_MARGIN_TO_TPC
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (h : WeilTwinPositiveMargin) : AttackOnTPC.TwinPrimeConjecture :=
  PRIME_LOG_MARGIN_TO_TPC weilReadout (WEIL_EXACT_RATIO_READOUT hW hRH)
    (WEIL_TWIN_MARGIN_TO_PRIME_LOG_MARGIN hW hRH h)

end MasterPackage.WeilTwoPointGramV36

#print axioms MasterPackage.WeilTwoPointGramV36.ORDERED_WEIL_GRAM_IFF_LITERAL
#print axioms MasterPackage.WeilTwoPointGramV36.WEIL_GRAM_ORDERED_APPROXIMATION
#print axioms MasterPackage.WeilTwoPointGramV36.WEIL_TWIN_PAIR_LAW_IFF_LITERAL_CURVATURE
#print axioms MasterPackage.WeilTwoPointGramV36.PAIR_LOG_MASS_NORMALIZED_ERROR_VANISHES
#print axioms MasterPackage.WeilTwoPointGramV36.SIGNED_ARC_CORRELATION_EQ_PAIR_LOG_MASS
#print axioms MasterPackage.WeilTwoPointGramV36.WEIL_TWIN_POSITIVE_MARGIN_TO_TPC
