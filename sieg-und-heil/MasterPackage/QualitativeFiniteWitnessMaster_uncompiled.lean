import MasterPackage.FiniteLocalObstruction_uncompiled
import MasterPackage.AffineTailTwinReductionV30
import MasterPackage.UniversalCayleyDefectSupremum

set_option autoImplicit false
noncomputable section

namespace MasterPackage.QualitativeFiniteWitnessMaster

open LanglandsAssembly SectorIdentity
open ChallengerDefinitions FiniteLocalObstruction AffineTailSectorGPRib
open AffineTailTwinReductionV30 ArithmeticSpecialisations
open UniversalCayleyDefectSupremum
open GoldbachConjecture.FiniteCore

/-!
SOURCE ONLY — UNCOMPILED.
A literal qualitative scalar master root uses a finite arithmetic witness
rather than a normalized correlation limit. It is equivalent to precisely
Universal RH-plus, Dickson and Strong Goldbach (and hence Twin Prime).
No singular-series provider, V32 stripping estimate, exact one-point
enumeration, or Herglotz representation is consumed.
The spectral Cayley supremum remains a global, noncomputable input; the
arithmetic checks reduce to finite searches with the stated cutoff.
-/

def GoldbachPairInRange (N : ℕ) : Prop :=
  ∃ p : ℕ, p < N ∧ p.Prime ∧ (N-p).Prime

theorem GOLDBACH_PAIR_IN_RANGE_IFF (N : ℕ) :
    GoldbachPairInRange N ↔ HasPrimePair N := by
  constructor
  · rintro ⟨p, hpN, hp, hq⟩
    exact ⟨p, N-p, hp, hq, by omega⟩
  · rintro ⟨p,q,hp,hq,hs⟩
    have hqpos := hq.pos
    exact ⟨p, by omega, hp, by
      have he : N-p = q := by omega
      rwa [he]⟩

def LiteralGoldbachPrefix (k : ℕ) : Prop :=
  ∀ N : ℕ, N ≤ k → 4 ≤ N → 2 ∣ N → GoldbachPairInRange N

/-- An eligible decoded system must exhibit an actual prime point before X.
Eligibility here uses only the finite local obstruction criterion. -/
def FiniteAffineTaskReady (m X : ℕ) : Prop :=
  match decodedAffineSystem m with
  | none => True
  | some S => FiniteEligibleCheck S →
      AffinePatternInWindow S (decodedAffineRadius m) X

theorem finiteAffineTaskReady_mono (m X Y : ℕ) (hXY : X ≤ Y)
    (h : FiniteAffineTaskReady m X) :
    FiniteAffineTaskReady m Y := by
  cases hS : decodedAffineSystem m with
  | none => simp [FiniteAffineTaskReady, hS]
  | some S =>
    simp only [FiniteAffineTaskReady, hS] at h ⊢
    intro hc
    obtain ⟨n, hnR, hnX, hp⟩ := h hc
    exact ⟨n, hnR, hnX.trans hXY, hp⟩

theorem finiteAffineTask_exists_of_Dickson
    (h : FiniteAffineSystem.DicksonConjecture) (m : ℕ) :
    ∃ X : ℕ, FiniteAffineTaskReady m X := by
  classical
  cases hS : decodedAffineSystem m with
  | none => exact ⟨0, by simp [FiniteAffineTaskReady, hS]⟩
  | some S =>
    by_cases hc : FiniteEligibleCheck S
    · have he := (ELIGIBLE_IFF_FINITE_LOCAL_CHECK S).mpr hc
      obtain ⟨n, hn, hp⟩ := h S he (decodedAffineRadius m)
      refine ⟨n, ?_⟩
      simp only [FiniteAffineTaskReady, hS]
      intro _
      exact ⟨n, hn, le_rfl, hp⟩
    · exact ⟨0, by simp [FiniteAffineTaskReady, hS, hc]⟩

/-- Monotonicity permits a single finite upper cutoff for each finite prefix
of all the coded affine-system/lower-radius obligations. -/
theorem finiteAffinePrefix_exists
    (h : FiniteAffineSystem.DicksonConjecture) :
    ∀ k : ℕ, ∃ X : ℕ, ∀ m : ℕ, m < k → FiniteAffineTaskReady m X := by
  intro k
  induction k with
  | zero =>
    exact ⟨0, by intro m hm; omega⟩
  | succ k ih =>
    obtain ⟨X, hX⟩ := ih
    obtain ⟨Y, hY⟩ := finiteAffineTask_exists_of_Dickson h k
    refine ⟨max X Y, ?_⟩
    intro m hm
    by_cases hmk : m < k
    · exact finiteAffineTaskReady_mono m X (max X Y) (le_max_left _ _)
        (hX m hmk)
    · have he : m = k := by omega
      subst m
      exact finiteAffineTaskReady_mono k Y (max X Y) (le_max_right _ _) hY

def FiniteArithmeticWitness (k X : ℕ) : Prop :=
  LiteralGoldbachPrefix k ∧ ∀ m : ℕ, m < k → FiniteAffineTaskReady m X

def qualitativeFiniteDefect (U : UniversalCompletedLFamily) (k X : ℕ) : ℝ := by
  classical
  exact universalCayleyDefectSup U + (if FiniteArithmeticWitness k X then 0 else 1)

def QualitativeFiniteSmallness (U : UniversalCompletedLFamily) : Prop :=
  ∀ k : ℕ, ∃ X : ℕ, k ≤ X ∧
    qualitativeFiniteDefect U k X < 1 / ((k : ℝ) + 1)

theorem cayley_le_qualitativeFiniteDefect
    (U : UniversalCompletedLFamily) (k X : ℕ) :
    universalCayleyDefectSup U ≤ qualitativeFiniteDefect U k X := by
  classical
  unfold qualitativeFiniteDefect
  split_ifs <;> linarith

theorem arithmeticWitness_of_small_defect
    (U : UniversalCompletedLFamily) (k X : ℕ)
    (h : qualitativeFiniteDefect U k X < 1 / ((k : ℝ) + 1)) :
    FiniteArithmeticWitness k X := by
  classical
  by_contra hn
  have hupper : (1 : ℝ) / ((k : ℝ)+1) ≤ 1 := by
    apply (div_le_iff₀ (show 0 < (k : ℝ)+1 by positivity)).mpr
    have hk : 0 ≤ (k : ℝ) := by positivity
    linarith
  unfold qualitativeFiniteDefect at h
  rw [if_neg hn] at h
  linarith [universalCayleyDefectSup_nonneg U]

theorem cayley_eq_zero_of_qualitativeFiniteSmallness
    (U : UniversalCompletedLFamily) (h : QualitativeFiniteSmallness U) :
    universalCayleyDefectSup U = 0 := by
  by_contra hn
  let c := universalCayleyDefectSup U
  have hc : 0 < c := lt_of_le_of_ne (universalCayleyDefectSup_nonneg U) (Ne.symm hn)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  obtain ⟨X, _, hX⟩ := h k
  have hsmall : 1 / ((k : ℝ) + 1) < c := by
    apply (div_lt_iff₀ (show 0 < (k : ℝ) + 1 by positivity)).mpr
    have hh := (div_lt_iff₀ hc).mp hk
    nlinarith only [hh, hc]
  have hle : c ≤ qualitativeFiniteDefect U k X :=
    cayley_le_qualitativeFiniteDefect U k X
  linarith

theorem QUALITATIVE_FINITE_SMALLNESS_TO_DICKSON
    (U : UniversalCompletedLFamily) (h : QualitativeFiniteSmallness U) :
    FiniteAffineSystem.DicksonConjecture := by
  intro S he R
  let m := affineTailTaskCode S R
  obtain ⟨X, _, hX⟩ := h (m+1)
  have hw := (arithmeticWitness_of_small_defect U (m+1) X hX).2 m
    (Nat.lt_succ_self m)
  have hh : FiniteEligibleCheck S → AffinePatternInWindow S R X := by
    simpa only [FiniteAffineTaskReady, m, decodedAffineSystem_taskCode,
      decodedAffineRadius_taskCode] using hw
  have hwin := hh ((ELIGIBLE_IFF_FINITE_LOCAL_CHECK S).mp he)
  obtain ⟨n, hn, _, hp⟩ := hwin
  exact ⟨n, hn, hp⟩

theorem QUALITATIVE_FINITE_SMALLNESS_TO_GOLDBACH
    (U : UniversalCompletedLFamily) (h : QualitativeFiniteSmallness U) :
    StrongGoldbach := by
  intro N h4 he
  obtain ⟨X, _, hX⟩ := h N
  exact (GOLDBACH_PAIR_IN_RANGE_IFF N).mp
    ((arithmeticWitness_of_small_defect U N X hX).1 N le_rfl h4 he)

/-- Exact converse, independent of the analytic V32–V34 candidates. -/
theorem QUALITATIVE_FINITE_SMALLNESS_OF_CHALLENGERS
    (U : UniversalCompletedLFamily)
    (hRH : UNIVERSAL_RH_PLUS U) (hD : FiniteAffineSystem.DicksonConjecture)
    (hG : StrongGoldbach) :
    QualitativeFiniteSmallness U := by
  classical
  intro k
  obtain ⟨Y, hY⟩ := finiteAffinePrefix_exists hD k
  let X := max k Y
  have hw : FiniteArithmeticWitness k X := by
    refine ⟨?_, ?_⟩
    · intro N _ h4 he
      exact (GOLDBACH_PAIR_IN_RANGE_IFF N).mpr (hG N h4 he)
    · intro m hm
      exact finiteAffineTaskReady_mono m Y X (le_max_right _ _) (hY m hm)
  refine ⟨X, le_max_left _ _, ?_⟩
  unfold qualitativeFiniteDefect
  rw [(UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO U).mp hRH, if_pos hw, add_zero]
  positivity

theorem QUALITATIVE_FINITE_MASTER_IFF_THREE_CHALLENGERS
    (U : UniversalCompletedLFamily) :
    QualitativeFiniteSmallness U ↔
      CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_STRONG_GOLDBACH := by
  constructor
  · intro h
    exact ⟨(UNIVERSAL_RH_IFF_CAYLEY_DEFECT_SUP_ZERO U).mpr
      (cayley_eq_zero_of_qualitativeFiniteSmallness U h),
      QUALITATIVE_FINITE_SMALLNESS_TO_DICKSON U h,
      QUALITATIVE_FINITE_SMALLNESS_TO_GOLDBACH U h⟩
  · rintro ⟨hr, hd, hg⟩
    exact QUALITATIVE_FINITE_SMALLNESS_OF_CHALLENGERS U hr hd hg

theorem QUALITATIVE_FINITE_MASTER_IFF_FOUR_CHALLENGERS
    (U : UniversalCompletedLFamily) :
    QualitativeFiniteSmallness U ↔
      CHALLENGER_UNIVERSAL_RH U ∧ CHALLENGER_DICKSON ∧
      CHALLENGER_TWIN_PRIME ∧ CHALLENGER_STRONG_GOLDBACH := by
  constructor
  · intro h
    obtain ⟨hr, hd, hg⟩ :=
      (QUALITATIVE_FINITE_MASTER_IFF_THREE_CHALLENGERS U).mp h
    have ht : CHALLENGER_TWIN_PRIME := by
      intro R
      obtain ⟨n, hn, hp⟩ := hd (pairPattern 2).toAffineSystem twinPair_eligible R
      exact ⟨n, hn, twinAt_of_pairPattern_primePattern hp⟩
    exact ⟨hr, hd, ht, hg⟩
  · rintro ⟨hr, hd, _, hg⟩
    exact QUALITATIVE_FINITE_SMALLNESS_OF_CHALLENGERS U hr hd hg

#print axioms finiteAffinePrefix_exists
#print axioms QUALITATIVE_FINITE_SMALLNESS_TO_DICKSON
#print axioms QUALITATIVE_FINITE_MASTER_IFF_THREE_CHALLENGERS
#print axioms QUALITATIVE_FINITE_MASTER_IFF_FOUR_CHALLENGERS

end MasterPackage.QualitativeFiniteWitnessMaster
