import MasterPackage.IndependentStatisticalSharpEdges_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators

namespace MasterPackage.IndependentDensityOneDiagonal

open IndependentCesaroWindowEdges IndependentCesaroMasterEdges
open IndependentCofinalGramEdges IndependentStatisticalSharpEdges

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
A nonnegative scalar loss with statistical limit zero has ONE density-one
set on which the loss converges ordinarily to zero. The diagonal set is
built from the quantitative prefix-density thresholds. It is not a
claim that the exceptional union of arbitrary countably many null sets
is itself null.
-/

def outsideIndicator (G : Set ℕ) (r : ℕ) : ℝ := by
  classical
  exact if r ∈ G then 0 else 1

def DensityOne (G : Set ℕ) : Prop := CesaroZero (outsideIndicator G)

def VanishesAlong (f : ℕ → ℝ) (G : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℕ, ∀ r : ℕ, R ≤ r → r ∈ G → f r < ε

def tolerance (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by
  unfold tolerance
  positivity

theorem tolerance_antitone : Antitone tolerance := by
  intro k j hkj
  unfold tolerance
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  have hc : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
  linarith

theorem tolerance_arbitrarily_small (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, tolerance k < ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  refine ⟨k, ?_⟩
  unfold tolerance
  apply (div_lt_iff₀ (by positivity : 0 < (k : ℝ)+1)).mpr
  have hh := (div_lt_iff₀ hε).mp hk
  nlinarith only [hh,hε]

/-- At stage r, impose every accuracy requirement whose density estimate
has already entered its eventual range. -/
def diagonalGood (f : ℕ → ℝ) (R : ℕ → ℕ) : Set ℕ :=
  {r | ∀ k : ℕ, k ≤ r → R k ≤ r → f r < tolerance k}

def activeStages (R : ℕ → ℕ) (X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter (fun k => R k ≤ X)

theorem activeStages_mem_iff (R : ℕ → ℕ) (X k : ℕ) :
    k ∈ activeStages R X ↔ k ≤ X ∧ R k ≤ X := by
  simp only [activeStages,Finset.mem_filter,Finset.mem_range]
  omega

theorem outsideIndicator_nonneg (G : Set ℕ) (r : ℕ) :
    0 ≤ outsideIndicator G r := by
  classical
  unfold outsideIndicator
  split_ifs <;> norm_num

theorem diagonalGood_vanishes (f : ℕ → ℝ) (R : ℕ → ℕ) :
    VanishesAlong f (diagonalGood f R) := by
  intro ε hε
  obtain ⟨k,hk⟩ := tolerance_arbitrarily_small ε hε
  refine ⟨max k (R k), ?_⟩
  intro r hr hg
  have hkr := (le_max_left k (R k)).trans hr
  have hRr := (le_max_right k (R k)).trans hr
  exact (hg k hkr hRr).trans hk

/-- For one prefix, all active requirements at earlier indices are
dominated by the strictest active tolerance at its right endpoint. -/
theorem DIAGONAL_BAD_PREFIX_DOMINATION
    (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (R : ℕ → ℕ)
    (X : ℕ) (hne : (activeStages R X).Nonempty)
    (r : ℕ) (hr : r ≤ X) :
    outsideIndicator (diagonalGood f R) r ≤
      exceptionIndicator f 0 (tolerance ((activeStages R X).max' hne)) r := by
  classical
  let m := (activeStages R X).max' hne
  by_cases hg : r ∈ diagonalGood f R
  · simpa only [outsideIndicator, if_pos hg] using
      exceptionIndicator_nonneg f 0 (tolerance m) r
  · have hbad : tolerance m ≤ f r := by
      by_contra! hsmall
      apply hg
      intro k hk hRk
      have hkmem : k ∈ activeStages R X :=
        (activeStages_mem_iff R X k).mpr ⟨hk.trans hr,hRk.trans hr⟩
      have hkm : k ≤ m := Finset.le_max' _ _ hkmem
      exact hsmall.trans_le (tolerance_antitone hkm)
    have hdist : tolerance m ≤ dist (f r) 0 := by
      simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (hf r)] using hbad
    simp only [outsideIndicator, if_neg hg, exceptionIndicator, if_pos hdist]

theorem DIAGONAL_GOOD_DENSITY_ONE
    (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (R : ℕ → ℕ)
    (hR : ∀ k X : ℕ, R k ≤ X →
      prefixMean (exceptionIndicator f 0 (tolerance k)) X < tolerance k) :
    DensityOne (diagonalGood f R) := by
  change Tendsto (prefixMean (outsideIndicator (diagonalGood f R))) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K,hK⟩ := tolerance_arbitrarily_small ε hε
  refine ⟨max K (R K), ?_⟩
  intro X hX
  have hKmem : K ∈ activeStages R X :=
    (activeStages_mem_iff R X K).mpr
      ⟨(le_max_left _ _).trans hX,(le_max_right _ _).trans hX⟩
  have hne : (activeStages R X).Nonempty := ⟨K,hKmem⟩
  let m := (activeStages R X).max' hne
  have hm : m ∈ activeStages R X := Finset.max'_mem _ _
  have hRX := ((activeStages_mem_iff R X m).mp hm).2
  have hKm : K ≤ m := Finset.le_max' _ _ hKmem
  have hb : prefixMean (outsideIndicator (diagonalGood f R)) X ≤
      prefixMean (exceptionIndicator f 0 (tolerance m)) X := by
    unfold prefixMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro r hr
    exact DIAGONAL_BAD_PREFIX_DOMINATION f hf R X hne r
      (by have := Finset.mem_range.mp hr; omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg
    (prefixMean_nonneg _ (outsideIndicator_nonneg _) X)]
  exact hb.trans_lt (((hR m X hRX).trans_le (tolerance_antitone hKm)).trans hK)

/-- The density-one set is selected once, not separately for each test. -/
theorem STATISTICAL_ZERO_TO_COMMON_DENSITY_ONE_SET
    (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (h : StatisticalLimit f 0) :
    ∃ G : Set ℕ, DensityOne G ∧ VanishesAlong f G := by
  classical
  have hex (k : ℕ) : ∃ R : ℕ, ∀ X : ℕ, R ≤ X →
      prefixMean (exceptionIndicator f 0 (tolerance k)) X < tolerance k := by
    obtain ⟨R,hR⟩ := (Metric.tendsto_atTop.mp (h (tolerance k) (tolerance_pos k)))
      (tolerance k) (tolerance_pos k)
    refine ⟨R, fun X hX => ?_⟩
    have hh := hR X hX
    rw [Real.dist_eq,sub_zero,abs_of_nonneg
      (prefixMean_nonneg _ (exceptionIndicator_nonneg f 0 (tolerance k)) X)] at hh
    exact hh
  choose R hR using hex
  exact ⟨diagonalGood f R, DIAGONAL_GOOD_DENSITY_ONE f hf R hR,
    diagonalGood_vanishes f R⟩

theorem CESARO_ZERO_TO_STATISTICAL_ZERO
    (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (h : CesaroZero f) :
    StatisticalLimit f 0 := by
  apply STATISTICAL_LIMIT_OF_EVENTUAL_ENERGY_GATE f f 0 hf h
  intro ε hε
  refine ⟨ε,hε,0, ?_⟩
  intro r _ hr
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (hf r)] using hr

theorem CESARO_ZERO_TO_COMMON_DENSITY_ONE_SET
    (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (h : CesaroZero f) :
    ∃ G : Set ℕ, DensityOne G ∧ VanishesAlong f G :=
  STATISTICAL_ZERO_TO_COMMON_DENSITY_ONE_SET f hf
    (CESARO_ZERO_TO_STATISTICAL_ZERO f hf h)

theorem densityOne_cofinal (G : Set ℕ) (h : DensityOne G) :
    ∀ R : ℕ, ∃ r : ℕ, R ≤ r ∧ r ∈ G := by
  classical
  have hb := CESARO_ZERO_TO_RELATIVE_GOOD_BRACKETS _
    (outsideIndicator_nonneg G) h
  have hs := RELATIVE_GOOD_BRACKETS_TO_ARBITRARILY_LATE_SMALL _ hb
  intro R
  obtain ⟨r,hr,hsmall⟩ := hs (1/2) (by norm_num) R
  refine ⟨r,hr, ?_⟩
  by_contra hn
  have hz : outsideIndicator G r = 1 := by simp [outsideIndicator,hn]
  rw [hz] at hsmall
  norm_num at hsmall

/-- A cofinal map into G whose range contains every element of G. This
permits standard sequence-valued Banach-Steinhaus on the ENTIRE good set,
rather than only a sparse extracted subsequence. -/
theorem DENSITY_ONE_COVERING_SEQUENCE (G : Set ℕ) (h : DensityOne G) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      (∀ j, φ j ∈ G) ∧ (∀ r ∈ G, φ r = r) := by
  classical
  choose ψ hψ hmem using densityOne_cofinal G h
  let φ : ℕ → ℕ := fun r => if r ∈ G then r else ψ r
  have hge (r : ℕ) : r ≤ φ r := by
    by_cases hr : r ∈ G
    · simp [φ,hr]
    · simpa only [φ,if_neg hr] using hψ r
  refine ⟨φ, ?_, ?_, ?_⟩
  · apply tendsto_atTop.2
    intro R
    filter_upwards [eventually_ge_atTop R] with r hr
    exact hr.trans (hge r)
  · intro j
    by_cases hj : j ∈ G
    · simpa [φ,hj] using hj
    · simpa only [φ,if_neg hj] using hmem j
  · intro r hr
    simp [φ,hr]

theorem VANISHES_ALONG_TO_SEQUENCE_ZERO
    (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) (G : Set ℕ)
    (h : VanishesAlong f G) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (hmem : ∀ j, φ j ∈ G) :
    Tendsto (fun j => f (φ j)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R,hR⟩ := h ε hε
  obtain ⟨J,hJ⟩ := eventually_atTop.1 ((tendsto_atTop.1 hφ) R)
  refine ⟨J, fun j hj => ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hf (φ j))]
  exact hR (φ j) (hJ j hj) (hmem j)

#print axioms DIAGONAL_BAD_PREFIX_DOMINATION
#print axioms DIAGONAL_GOOD_DENSITY_ONE
#print axioms CESARO_ZERO_TO_COMMON_DENSITY_ONE_SET
#print axioms DENSITY_ONE_COVERING_SEQUENCE

end MasterPackage.IndependentDensityOneDiagonal
