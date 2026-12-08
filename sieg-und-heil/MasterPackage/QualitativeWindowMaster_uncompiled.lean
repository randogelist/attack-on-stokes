import MasterPackage.UniversalCayleyDefectSupremum
import MasterPackage.AffineCorrelationSectorGPRib
import MasterPackage.AffineTailTwinReductionV30
import MasterPackage.GoldbachExact
import MasterPackage.DiagonalDefectEdges_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.QualitativeWindowMaster_uncompiled

open LanglandsAssembly
open SectorIdentity
open ChallengerDefinitions
open ArithmeticSpecialisations
open AffineCorrelationSectorGPRib
open AffineTailSectorGPRib
open AffineTailTwinReductionV30
open GoldbachSectorGPRib
open GoldbachExact
open UniversalCayleyDefectSupremum
open DiagonalDefectEdges

/-! UNCOMPILED. An exact qualitative finite-window normal form for RH,
Dickson, TPC and Goldbach. Unlike a positive normalized-correlation
criterion, it is equivalent to the qualitative conjunction and requires
no prime-power stripping or singular-series convergence. The Cayley
supremum is still global; this is not an executable decision procedure. -/

def AffineTasksInWindow (T : Finset ℕ) (R X : ℕ) : Prop :=
  ∀ m ∈ T, ∀ S : FiniteAffineSystem, decodedCorrelationSystem m = some S →
    S.Eligible → AffinePatternInWindow S R X

theorem affineTasksInWindow_mono (T : Finset ℕ) (R X Y : ℕ)
    (hXY : X ≤ Y) (h : AffineTasksInWindow T R X) :
    AffineTasksInWindow T R Y := by
  intro m hm S hd he
  obtain ⟨n, hn, hnX, hp⟩ := h m hm S hd he
  exact ⟨n, hn, hnX.trans hXY, hp⟩

/-- Dickson supplies a common finite upper cutoff for any finite batch
of tasks. The prime witness is allowed to differ by task. -/
theorem DICKSON_TO_COMMON_FINITE_WINDOW
    (hD : FiniteAffineSystem.DicksonConjecture) (T : Finset ℕ) (R : ℕ) :
    ∃ X : ℕ, R ≤ X ∧ AffineTasksInWindow T R X := by
  classical
  have hEach : ∀ m : ℕ, ∃ n : ℕ, R ≤ n ∧
      ∀ S : FiniteAffineSystem, decodedCorrelationSystem m = some S →
        S.Eligible → S.PrimePatternAt n := by
    intro m
    cases hd : decodedCorrelationSystem m with
    | none =>
      refine ⟨R, le_rfl, ?_⟩
      intro S hEq _he
      rw [hd] at hEq
      cases hEq
    | some S =>
      by_cases he : S.Eligible
      · obtain ⟨n, hn, hp⟩ := hD S he R
        refine ⟨n, hn, ?_⟩
        intro S' hEq _he'
        rw [hd] at hEq
        have hSS' := Option.some.inj hEq
        subst S'
        exact hp
      · refine ⟨R, le_rfl, ?_⟩
        intro S' hEq he'
        rw [hd] at hEq
        have hSS' := Option.some.inj hEq
        subst S'
        exact False.elim (he he')
  choose n hn hPrime using hEach
  let X := R + ∑ m ∈ T, n m
  have hRX : R ≤ X := by dsimp [X]; omega
  refine ⟨X, hRX, ?_⟩
  intro m hm S hd he
  have hle : n m ≤ ∑ j ∈ T, n j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) hm
  exact ⟨n m, hn m, by dsimp [X]; omega, hPrime m S hd he⟩

def QualitativeWindowValid (k X : ℕ) : Prop :=
  GoldbachValidUpTo k ∧ AffineTasksInWindow (Finset.range k) k X

def QualitativeWindowLaw : Prop :=
  ∀ k : ℕ, ∃ X : ℕ, k ≤ X ∧ QualitativeWindowValid k X

/-- Cofinal common finite-window validity is EXACTLY the two literal
arithmetic conjectures; it is not a density or correlation estimate. -/
theorem QUALITATIVE_WINDOWS_IFF_DICKSON_GOLDBACH :
    QualitativeWindowLaw ↔ CHALLENGER_DICKSON ∧ CHALLENGER_STRONG_GOLDBACH := by
  constructor
  · intro h
    constructor
    · intro S he R
      let m := affineCorrelationTaskCode S
      let k := max R (m + 1)
      obtain ⟨X, _hkX, _hG, hA⟩ := h k
      have hm : m ∈ Finset.range k := Finset.mem_range.mpr
        (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right R (m + 1)))
      obtain ⟨n, hn, _hnX, hp⟩ := hA m hm S
        (decodedCorrelationSystem_taskCode S) he
      exact ⟨n, (le_max_left R (m + 1)).trans hn, hp⟩
    · apply GOLDBACH_ALL_RANGE_WEIGHTED_POSITIVE_TO_STRONG_GOLDBACH
      intro N h4 he
      obtain ⟨X, _hNX, hG, _hA⟩ := h N
      exact hG N le_rfl h4 he
  · rintro ⟨hD, hG⟩ k
    obtain ⟨X, hkX, hA⟩ := DICKSON_TO_COMMON_FINITE_WINDOW hD (Finset.range k) k
    have hW := STRONG_GOLDBACH_IFF_ALL_RANGE_WEIGHTED_POSITIVE.mp hG
    exact ⟨X, hkX, (fun N _hNk h4 he => hW N h4 he), hA⟩

def qualitativeWindowDefect (k X : ℕ) : ℝ := by
  classical
  exact if QualitativeWindowValid k X then 0 else 1

theorem qualitativeWindowDefect_nonneg (k X : ℕ) :
    0 ≤ qualitativeWindowDefect k X := by
  unfold qualitativeWindowDefect
  split_ifs <;> norm_num

def QualitativeMasterDefect (U : UniversalCompletedLFamily) (k X : ℕ) : ℝ :=
  universalCayleyDefectSup U + qualitativeWindowDefect k X

def QualitativeMasterSmallness (U : UniversalCompletedLFamily) : Prop :=
  ∀ k : ℕ, ∃ X : ℕ, k ≤ X ∧
    QualitativeMasterDefect U k X < 1 / ((k : ℝ) + 1)

theorem QUALITATIVE_MASTER_IFF_RH_AND_WINDOWS
    (U : UniversalCompletedLFamily) :
    QualitativeMasterSmallness U ↔ UNIVERSAL_RH_PLUS U ∧ QualitativeWindowLaw := by
  constructor
  · intro h
    have hz : universalCayleyDefectSup U = 0 := by
      by_contra hn
      have hp : 0 < universalCayleyDefectSup U :=
        lt_of_le_of_ne (universalCayleyDefectSup_nonneg U) (Ne.symm hn)
      obtain ⟨k, hk⟩ := reciprocal_nat_eventually_lt _ hp
      obtain ⟨X, _hX, hD⟩ := h k
      have hN := qualitativeWindowDefect_nonneg k X
      unfold QualitativeMasterDefect at hD
      linarith [hk k le_rfl]
    refine ⟨(UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO U).mpr hz, ?_⟩
    intro k
    obtain ⟨X, hX, hD⟩ := h k
    refine ⟨X, hX, ?_⟩
    by_contra hn
    have hden : 0 < (k : ℝ) + 1 := by positivity
    have hb : 1 / ((k : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ hden).mpr
      linarith [Nat.cast_nonneg (α := ℝ) k]
    simp [QualitativeMasterDefect, qualitativeWindowDefect, hz, hn] at hD
    linarith
  · rintro ⟨hRH, hW⟩ k
    obtain ⟨X, hkX, hX⟩ := hW k
    refine ⟨X, hkX, ?_⟩
    have hz := (UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO U).mp hRH
    simp only [QualitativeMasterDefect, qualitativeWindowDefect, hX, if_true,
      hz, add_zero]
    positivity

theorem DICKSON_TO_TPC (hD : CHALLENGER_DICKSON) :
    CHALLENGER_TWIN_PRIME := by
  intro R
  obtain ⟨n, hn, hp⟩ := hD (pairPattern 2).toAffineSystem twinPair_eligible R
  exact ⟨n, hn, twinAt_of_pairPattern_primePattern hp⟩

theorem QUALITATIVE_MASTER_SMALLNESS_IFF_FOUR_CHALLENGERS
    (U : UniversalCompletedLFamily) :
    QualitativeMasterSmallness U ↔
      CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
        CHALLENGER_TWIN_PRIME ∧ CHALLENGER_STRONG_GOLDBACH := by
  constructor
  · intro h
    obtain ⟨hRH, hW⟩ := (QUALITATIVE_MASTER_IFF_RH_AND_WINDOWS U).mp h
    obtain ⟨hD, hG⟩ := QUALITATIVE_WINDOWS_IFF_DICKSON_GOLDBACH.mp hW
    exact ⟨hRH, hD, DICKSON_TO_TPC hD, hG⟩
  · rintro ⟨hRH, hD, _hTPC, hG⟩
    exact (QUALITATIVE_MASTER_IFF_RH_AND_WINDOWS U).mpr
      ⟨hRH, QUALITATIVE_WINDOWS_IFF_DICKSON_GOLDBACH.mpr ⟨hD, hG⟩⟩

#print axioms DICKSON_TO_COMMON_FINITE_WINDOW
#print axioms QUALITATIVE_WINDOWS_IFF_DICKSON_GOLDBACH
#print axioms QUALITATIVE_MASTER_SMALLNESS_IFF_FOUR_CHALLENGERS

end MasterPackage.QualitativeWindowMaster_uncompiled
