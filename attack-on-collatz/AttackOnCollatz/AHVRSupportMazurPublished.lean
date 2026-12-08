import AttackOnCollatz.AHVRSupportMazur

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace AttackOnCollatz

/-!
# Published Mazur density interface

This module separates the exact published ordinary-Collatz conclusions from the
stronger optional minimum-basin provider.  The published fixed-target theorem
requires a target not divisible by three, while the separately published
nonconvergence theorem gives positive lower density of all exceptions from one
counterexample.  Accordingly, the primary interface below has exactly two
fields: target-one density and nonconvergence density.

The module also proves the elementary equivalence between ordinary and shortcut
reachability of one and transfers the published count-below normalization to
the package's uniform integer means.
-/

/-- Ordinary, unaccelerated Collatz step. -/
def publishedOrdinaryStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iteration of the ordinary Collatz step. -/
def publishedOrdinaryIter : ℕ → ℕ → ℕ
  | 0, n => n
  | t + 1, n => publishedOrdinaryIter t (publishedOrdinaryStep n)

/-- Ordinary reachability of one. -/
def PublishedOrdinaryReachesOne (n : ℕ) : Prop :=
  ∃ t : ℕ, publishedOrdinaryIter t n = 1

/-- Ordinary Collatz in the convention of the published theorem. -/
def PublishedOrdinaryCollatz : Prop :=
  ∀ n : ℕ, 0 < n → PublishedOrdinaryReachesOne n

theorem publishedOrdinaryIter_add (a b n : ℕ) :
    publishedOrdinaryIter (a + b) n =
      publishedOrdinaryIter b (publishedOrdinaryIter a n) := by
  induction a generalizing n with
  | zero => simp [publishedOrdinaryIter]
  | succ a ih =>
      rw [Nat.succ_add]
      change publishedOrdinaryIter (a + b) (publishedOrdinaryStep n) =
        publishedOrdinaryIter b
          (publishedOrdinaryIter a (publishedOrdinaryStep n))
      exact ih (publishedOrdinaryStep n)

/-- One shortcut step is one or two ordinary steps. -/
theorem publishedOrdinary_step_simulates_shortcut (n : ℕ) :
    ∃ t : ℕ, publishedOrdinaryIter t n = step n := by
  by_cases h : n % 2 = 0
  · exact ⟨1, by simp [publishedOrdinaryIter, publishedOrdinaryStep, step, h]⟩
  · have hodd : n % 2 = 1 := by omega
    have heven : (3 * n + 1) % 2 = 0 := by omega
    exact ⟨2, by
      simp [publishedOrdinaryIter, publishedOrdinaryStep, step, h, heven]⟩

/-- Every finite shortcut iterate is attained by an ordinary iterate. -/
theorem publishedOrdinaryIter_simulates_shortcutIter (k n : ℕ) :
    ∃ t : ℕ, publishedOrdinaryIter t n = iterate k n := by
  induction k generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
      obtain ⟨a, ha⟩ := publishedOrdinary_step_simulates_shortcut n
      obtain ⟨b, hb⟩ := ih (step n)
      refine ⟨a + b, ?_⟩
      rw [publishedOrdinaryIter_add, ha]
      simpa [iterate] using hb

/-- An ordinary path to an odd target compresses to a shortcut path. -/
theorem shortcutIter_reaches_odd_of_publishedOrdinaryIter
    {n a k : ℕ} (haodd : a % 2 = 1)
    (h : publishedOrdinaryIter k n = a) :
    ∃ j : ℕ, iterate j n = a := by
  induction k generalizing n with
  | zero =>
      exact ⟨0, by simpa [publishedOrdinaryIter, iterate] using h⟩
  | succ k ih =>
      change publishedOrdinaryIter k (publishedOrdinaryStep n) = a at h
      obtain ⟨j, hj⟩ := ih h
      by_cases hn : n % 2 = 0
      · refine ⟨j + 1, ?_⟩
        change iterate j (step n) = a
        have hs : step n = publishedOrdinaryStep n := by
          simp [step, publishedOrdinaryStep, hn]
        rw [hs]
        exact hj
      · have hnodd : n % 2 = 1 := by omega
        have heven : (3 * n + 1) % 2 = 0 := by omega
        have hstepOrd : step (publishedOrdinaryStep n) = step n := by
          simp [publishedOrdinaryStep, step, hn, heven]
        cases j with
        | zero =>
            have heq : publishedOrdinaryStep n = a := by
              simpa [iterate] using hj
            have hOrdEven : publishedOrdinaryStep n % 2 = 0 := by
              simp [publishedOrdinaryStep, hn, heven]
            rw [heq] at hOrdEven
            omega
        | succ j =>
            refine ⟨j + 1, ?_⟩
            change iterate j (step n) = a
            have hj' : iterate j (step (publishedOrdinaryStep n)) = a := by
              simpa [iterate] using hj
            rw [hstepOrd] at hj'
            exact hj'

/-- Ordinary and shortcut reachability of one are equivalent. -/
theorem publishedOrdinaryReachesOne_iff_shortcutReachability (n : ℕ) :
    PublishedOrdinaryReachesOne n ↔ ∃ t : ℕ, iterate t n = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    exact shortcutIter_reaches_odd_of_publishedOrdinaryIter
      (by norm_num : (1 : ℕ) % 2 = 1) hk
  · rintro ⟨k, hk⟩
    obtain ⟨t, ht⟩ := publishedOrdinaryIter_simulates_shortcutIter k n
    exact ⟨t, ht.trans hk⟩

/-- Ordinary reachability of one equals actual orbit-minimum one. -/
theorem publishedOrdinaryReachesOne_iff_orbitMinimum_eq_one
    {n : ℕ} (hn : 0 < n) :
    PublishedOrdinaryReachesOne n ↔ orbitMinimum n = 1 :=
  (publishedOrdinaryReachesOne_iff_shortcutReachability n).trans
    (orbitMinimum_eq_one_iff_reaches_one hn).symm

/-- The ordinary and shortcut/orbit-minimum Collatz statements coincide. -/
theorem publishedOrdinaryCollatz_iff_orbitMinimumCollatz :
    PublishedOrdinaryCollatz ↔ OrbitMinimumCollatz := by
  constructor
  · intro h n hn
    exact (publishedOrdinaryReachesOne_iff_orbitMinimum_eq_one hn).mp
      (h n hn)
  · intro h n hn
    exact (publishedOrdinaryReachesOne_iff_orbitMinimum_eq_one hn).mpr
      (h n hn)

/-- Number of positive integers strictly below `X` satisfying `P`. -/
noncomputable def publishedPositiveCountBelow
    (P : ℕ → Prop) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.range X).filter (fun n => 0 < n ∧ P n)).card

/-- Every positive integer below `X` belongs to the package's inclusive start
window at cutoff `X`. -/
theorem publishedPositiveCountBelow_le_startsFilter
    (P : ℕ → Prop) (X : ℕ) :
    publishedPositiveCountBelow P X ≤ ((starts X).filter P).card := by
  classical
  unfold publishedPositiveCountBelow
  apply Finset.card_le_card
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hnRange, ⟨hnPos, hnP⟩⟩
  apply Finset.mem_filter.mpr
  refine ⟨?_, hnP⟩
  unfold starts
  exact Finset.mem_Icc.mpr
    ⟨by omega, by have := Finset.mem_range.mp hnRange; omega⟩

/-- Indicator form of the package's uniform integer mean. -/
theorem integerMean_indicator_eq_fraction
    (X : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    integerMean X (fun n => if P n then (1 : ℝ) else 0) =
      (((starts X).filter P).card : ℝ) / (X : ℝ) := by
  have hsum :
      (∑ n ∈ starts X, if P n then (1 : ℝ) else 0) =
        (((starts X).filter P).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hP : P n <;> simp [hP]
  unfold integerMean
  rw [hsum, div_eq_mul_inv, mul_comm]

/-- A published count-below lower density gives the same lower bound for the
inclusive uniform mean used by this package. -/
theorem integerMean_lower_of_publishedCount
    (P : ℕ → Prop) {c : ℝ} {X₀ : ℕ}
    (hCount : ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ≤ (publishedPositiveCountBelow P X : ℝ)) :
    ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X →
      c ≤ integerMean X (fun n => if P n then (1 : ℝ) else 0) := by
  classical
  refine ⟨max 1 X₀, ?_⟩
  intro X hX
  have hXone : 1 ≤ X := (Nat.le_max_left 1 X₀).trans hX
  have hXX₀ : X₀ ≤ X := (Nat.le_max_right 1 X₀).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXone
  have hSubset :
      (publishedPositiveCountBelow P X : ℝ) ≤
        (((starts X).filter P).card : ℝ) := by
    exact_mod_cast publishedPositiveCountBelow_le_startsFilter P X
  have hMul :
      c * (X : ℝ) ≤ (((starts X).filter P).card : ℝ) :=
    (hCount X hXX₀).trans hSubset
  rw [integerMean_indicator_eq_fraction]
  exact (le_div_iff₀ hXpos).2 hMul

/-- Published ordinary-map conclusions, in their exact two-root form: positive
lower density of the target-one predecessor set and positive lower density of
nonconvergence if a counterexample exists. -/
structure MazurPublishedOrdinaryDensity : Prop where
  targetOne :
    ∃ γ : ℝ, 0 < γ ∧ ∃ X₀ : ℕ,
      ∀ X : ℕ, X₀ ≤ X →
        γ * (X : ℝ) ≤
          (publishedPositiveCountBelow PublishedOrdinaryReachesOne X : ℝ)
  nonconvergence :
    (∃ n : ℕ, 0 < n ∧ ¬ PublishedOrdinaryReachesOne n) →
      ∃ δ : ℝ, 0 < δ ∧ ∃ X₀ : ℕ,
        ∀ X : ℕ, X₀ ≤ X →
          δ * (X : ℝ) ≤
            (publishedPositiveCountBelow
              (fun n => ¬ PublishedOrdinaryReachesOne n) X : ℝ)

/-- Ordinary target-one density transfers to the good orbit-minimum basin. -/
theorem mazurGoodDensityGap_of_publishedOrdinary
    (hMazur : MazurPublishedOrdinaryDensity) :
    MazurGoodDensityGap := by
  obtain ⟨γ, hγ, X₀, hCount⟩ := hMazur.targetOne
  obtain ⟨X₁, hMean⟩ :=
    integerMean_lower_of_publishedCount
      PublishedOrdinaryReachesOne hCount
  refine ⟨γ, hγ, X₁, ?_⟩
  intro X hX
  have hLower := hMean X hX
  have hEq :
      integerMean X
          (fun n => if PublishedOrdinaryReachesOne n then (1 : ℝ) else 0) =
        integerGoodMass X := by
    unfold integerGoodMass integerMean
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hnPos : 0 < n := by
      have hnIcc := Finset.mem_Icc.mp hn
      omega
    have hiff := publishedOrdinaryReachesOne_iff_orbitMinimum_eq_one hnPos
    by_cases hOrd : PublishedOrdinaryReachesOne n
    · have hMin := hiff.mp hOrd
      simp [goodMinimumIndicator, hOrd, hMin]
    · have hMin : orbitMinimum n ≠ 1 := fun hm => hOrd (hiff.mpr hm)
      simp [goodMinimumIndicator, hOrd, hMin]
  rw [hEq] at hLower
  exact hLower

/-- The published nonconvergence-density theorem transfers to the bad
orbit-minimum mass. -/
theorem mazurBadDensityGap_of_publishedOrdinary
    (hMazur : MazurPublishedOrdinaryDensity) :
    MazurBadDensityGap := by
  intro hNotCollatz
  unfold OrbitMinimumCollatz at hNotCollatz
  push_neg at hNotCollatz
  obtain ⟨n, hnPos, hnBad⟩ := hNotCollatz
  have hOrdBad : ¬ PublishedOrdinaryReachesOne n := by
    intro hOrd
    exact hnBad
      ((publishedOrdinaryReachesOne_iff_orbitMinimum_eq_one hnPos).mp hOrd)
  obtain ⟨δ, hδ, X₀, hCount⟩ :=
    hMazur.nonconvergence ⟨n, hnPos, hOrdBad⟩
  obtain ⟨X₁, hMean⟩ :=
    integerMean_lower_of_publishedCount
      (fun m => ¬ PublishedOrdinaryReachesOne m) hCount
  refine ⟨δ, hδ, X₁, ?_⟩
  intro X hX
  have hLower := hMean X hX
  have hEq :
      integerMean X
          (fun m => if ¬ PublishedOrdinaryReachesOne m then (1 : ℝ) else 0) =
        integerBadMass X := by
    unfold integerBadMass integerMean
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hmPos : 0 < m := by
      have hmIcc := Finset.mem_Icc.mp hm
      omega
    have hiff := publishedOrdinaryReachesOne_iff_orbitMinimum_eq_one hmPos
    by_cases hOrd : PublishedOrdinaryReachesOne m
    · have hMin := hiff.mp hOrd
      simp [badMinimumIndicator, hOrd, hMin]
    · have hMin : orbitMinimum m ≠ 1 := fun hMin => hOrd (hiff.mpr hMin)
      simp [badMinimumIndicator, hOrd, hMin]
  rw [hEq] at hLower
  exact hLower

/-- Primary literature-aligned pair-defect H2 closure. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_PAIR_DEFECT_H2_CLOSURE
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate)
    (hH2 : CollatzMaskedMovingPairDefectH2) :
    PublishedOrdinaryCollatz := by
  apply publishedOrdinaryCollatz_iff_orbitMinimumCollatz.mpr
  exact AHVRPNT_MAZUR_COLLATZ_PAIR_DEFECT_H2_CLOSURE
    (mazurGoodDensityGap_of_publishedOrdinary hMazur)
    (mazurBadDensityGap_of_publishedOrdinary hMazur)
    hVariance hH2

/-- Literature-aligned equivalence between ordinary Collatz and vanishing
prime-pair mismatch. -/
theorem AHVRPNT_MAZUR_PUBLISHED_COLLATZ_IFF_PAIR_DEFECT_ZERO
    (hMazur : MazurPublishedOrdinaryDensity)
    (hVariance : FixedWindowVarianceRate) :
    PublishedOrdinaryCollatz ↔ PrimeMinimumPairDefectZero := by
  rw [publishedOrdinaryCollatz_iff_orbitMinimumCollatz]
  exact AHVRPNT_ORBIT_MINIMUM_COLLATZ_IFF_PAIR_DEFECT_ZERO
    (mazurGoodDensityGap_of_publishedOrdinary hMazur)
    (mazurBadDensityGap_of_publishedOrdinary hMazur)
    hVariance

end AttackOnCollatz
