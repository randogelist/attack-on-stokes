import SaturationCore
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

noncomputable section

namespace ConditionalClosure

open CollatzAP Filter Topology
open scoped BigOperators

local instance (n : ℕ) : Decidable (DInf n) := Classical.propDecidable _

def harmonic (X : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹

def logWeight (p : ℕ → Prop) (X : ℕ) : ℝ := by
  classical
  exact ∑ n ∈ Finset.Icc 1 X, if p n then (n : ℝ)⁻¹ else 0

/-- Exact harmonic counting measure on positive starting values at most X. -/
def logMass (p : ℕ → Prop) (X : ℕ) : ℝ := logWeight p X / harmonic X

theorem harmonic_nonneg (X : ℕ) : 0 ≤ harmonic X := by
  exact Finset.sum_nonneg (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n))

theorem logWeight_nonneg (p : ℕ → Prop) (X : ℕ) : 0 ≤ logWeight p X := by
  classical
  apply Finset.sum_nonneg
  intro n _
  split_ifs <;> positivity

theorem logMass_nonneg (p : ℕ → Prop) (X : ℕ) : 0 ≤ logMass p X :=
  div_nonneg (logWeight_nonneg p X) (harmonic_nonneg X)

theorem logWeight_mono {p q : ℕ → Prop} (h : ∀ n, p n → q n) (X : ℕ) :
    logWeight p X ≤ logWeight q X := by
  classical
  apply Finset.sum_le_sum
  intro n _
  by_cases hp : p n
  · simp [hp, h n hp]
  · simp only [hp, ite_false]
    split_ifs <;> positivity

theorem logMass_mono {p q : ℕ → Prop} (h : ∀ n, p n → q n) (X : ℕ) :
    logMass p X ≤ logMass q X :=
  div_le_div_of_nonneg_right (logWeight_mono h X) (harmonic_nonneg X)

theorem logMass_le_one (p : ℕ → Prop) (X : ℕ) : logMass p X ≤ 1 := by
  have hle : logWeight p X ≤ harmonic X := by
    classical
    apply Finset.sum_le_sum
    intro n _
    split_ifs <;> simp [inv_nonneg.mpr (show (0 : ℝ) ≤ n by positivity)]
  exact div_le_one_of_le₀ hle (harmonic_nonneg X)

theorem logMass_empty (X : ℕ) : logMass (fun _ => False) X = 0 := by
  simp [logMass, logWeight]

theorem logMass_congr {p q : ℕ → Prop} (h : ∀ n, p n ↔ q n) (X : ℕ) :
    logMass p X = logMass q X := by
  have hpq : p = q := funext (fun n => propext (h n))
  rw [hpq]

theorem logMass_union_le (p q : ℕ → Prop) (X : ℕ) :
    logMass (fun n => p n ∨ q n) X ≤ logMass p X + logMass q X := by
  classical
  have hsum : logWeight (fun n => p n ∨ q n) X ≤ logWeight p X + logWeight q X := by
    unfold logWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro n _
    by_cases hp : p n <;> by_cases hq : q n <;>
      simp [hp, hq, inv_nonneg.mpr (show (0 : ℝ) ≤ n by positivity)]
  simpa [logMass, add_div] using
    div_le_div_of_nonneg_right hsum (harmonic_nonneg X)

/-- For a nonnegative bounded sequence this is exactly zero lower limit.
The cutoff is arbitrarily large; one small interval cannot certify it. -/
def LowerZero (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ X₀ : ℕ, ∃ X : ℕ,
    X₀ ≤ X ∧ 2 ≤ X ∧ f X < ε

def LowerLogZero (p : ℕ → Prop) : Prop := LowerZero (logMass p)

theorem lowerZero_iff_liminf_zero (f : ℕ → ℝ) (hlo : ∀ X, 0 ≤ f X)
    (hhi : ∀ X, f X ≤ 1) : LowerZero f ↔ Filter.liminf f atTop = 0 := by
  have hb : IsBoundedUnder (· ≥ ·) atTop f := by
    refine ⟨0, ?_⟩
    change ∀ᶠ X : ℕ in atTop, 0 ≤ f X
    exact Eventually.of_forall hlo
  have hc : IsCoboundedUnder (· ≥ ·) atTop f :=
    isCoboundedUnder_ge_of_le atTop hhi
  have hnon : 0 ≤ Filter.liminf f atTop :=
    le_liminf_of_le hc (Eventually.of_forall hlo)
  constructor
  · intro hz
    apply le_antisymm ((liminf_le_iff hc hb).mpr ?_) hnon
    intro ε hε
    apply frequently_atTop.mpr
    intro X₀
    obtain ⟨X, hX, _, hs⟩ := hz ε hε X₀
    exact ⟨X, hX, hs⟩
  · intro heq ε hε X₀
    have hf := (liminf_le_iff hc hb).mp (le_of_eq heq) ε hε
    obtain ⟨X, hX, hs⟩ := frequently_atTop.mp hf (max X₀ 2)
    exact ⟨X, le_trans (le_max_left _ _) hX, le_trans (le_max_right _ _) hX, hs⟩

theorem lower_log_zero_iff_liminf_zero (p : ℕ → Prop) :
    LowerLogZero p ↔ Filter.liminf (logMass p) atTop = 0 :=
  lowerZero_iff_liminf_zero _ (logMass_nonneg p) (logMass_le_one p)

def PositiveLowerLog (p : ℕ → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ε ≤ logMass p X

theorem positive_lower_log_excludes_zero {p : ℕ → Prop}
    (hp : PositiveLowerLog p) : ¬ LowerLogZero p := by
  obtain ⟨ε, hε, X₀, hbound⟩ := hp
  intro hz
  obtain ⟨X, hX, _, hsmall⟩ := hz ε hε X₀
  exact (not_lt_of_ge (hbound X hX)) hsmall

theorem lower_log_zero_iff_not_positive (p : ℕ → Prop) :
    LowerLogZero p ↔ ¬ PositiveLowerLog p := by
  classical
  constructor
  · intro hz hp
    exact positive_lower_log_excludes_zero hp hz
  · intro hp ε hε X₀
    by_contra hnone
    have hlarge : ∀ X : ℕ, max X₀ 2 ≤ X → ε ≤ logMass p X := by
      intro X hX
      apply le_of_not_gt
      intro hlt
      exact hnone ⟨X, le_trans (le_max_left _ _) hX,
        le_trans (le_max_right _ _) hX, hlt⟩
    exact hp ⟨ε, hε, max X₀ 2, hlarge⟩

/-- Elementary summation-by-parts bridge. Its proof is in NaturalToLog.lean. -/
def NaturalToLogTransfer : Prop :=
  ∀ p : ℕ → Prop, DensityCounts.PositiveLower p → PositiveLowerLog p

def SmallClasses (Y n : ℕ) : Prop := DInf (mu n) ∧ mu n ≤ Y

def W (Y X : ℕ) : ℝ := logMass (SmallClasses Y) X

def classWeight (X c : ℕ) : ℝ := logMass (fun n => mu n = c) X

/-- Literal finite sum of class weights; classes with representatives above Y
are absent. This identifies W with the quantity in the mathematical argument. -/
theorem finite_class_mass_formula (Y X : ℕ) :
    W Y X = ∑ c ∈ Finset.Icc 1 Y, if DInf c then classWeight X c else 0 := by
  classical
  have hsum : logWeight (SmallClasses Y) X =
      ∑ c ∈ Finset.Icc 1 Y, if DInf c then logWeight (fun n => mu n = c) X else 0 := by
    calc
      logWeight (SmallClasses Y) X =
          ∑ n ∈ Finset.Icc 1 X, ∑ c ∈ Finset.Icc 1 Y,
            if DInf c then (if mu n = c then (n : ℝ)⁻¹ else 0) else 0 := by
        unfold logWeight
        apply Finset.sum_congr rfl
        intro n hn
        have hpos : 0 < n := by have := (Finset.mem_Icc.mp hn).1; omega
        have hmu : 1 ≤ mu n := (mu_spec hpos).1
        have hs : (∑ c ∈ Finset.Icc 1 Y,
            if DInf c then (if mu n = c then (n : ℝ)⁻¹ else 0) else 0) =
            ∑ c ∈ Finset.Icc 1 Y,
              if c = mu n then (if DInf c then (n : ℝ)⁻¹ else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          by_cases hc : c = mu n
          · subst c; simp
          · have hc' : mu n ≠ c := Ne.symm hc
            simp [hc, hc']
        rw [hs]
        simp only [Finset.sum_ite_eq', Finset.mem_Icc, hmu, true_and, SmallClasses]
        by_cases hd : DInf (mu n) <;> by_cases hy : mu n ≤ Y <;> simp [hd, hy]
      _ = ∑ c ∈ Finset.Icc 1 Y, ∑ n ∈ Finset.Icc 1 X,
            if DInf c then (if mu n = c then (n : ℝ)⁻¹ else 0) else 0 :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro c _
        by_cases hc : DInf c
        · simp only [hc, ite_true]
          unfold logWeight
          apply Finset.sum_congr rfl
          intro n _
          by_cases he : mu n = c <;> simp [he]
        · simp [hc]
  unfold W logMass classWeight
  rw [hsum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : DInf c <;> simp [hc, logMass]

theorem bad_iff_minimum_in_stage (j n : ℕ) :
    Bad n ↔ D j (mu n) := by
  constructor
  · intro hb
    exact (bad_iff_mu_in_dinf n).mp hb j
  · intro hd
    have hn : 0 < n := by
      by_contra h
      have hz : n = 0 := by omega
      have hp := hd.1.1
      rw [hz, mu_zero] at hp
      omega
    refine ⟨hn, ?_⟩
    intro ht
    have hm := (terminates_iff_mu_one hn).mp ht
    have hc := hd.1
    rw [hm] at hc
    exact one_not_frozen hc

theorem weighted_stage_mass_exact (j X : ℕ) :
    logMass (fun n => D j (mu n)) X = logMass Bad X :=
  logMass_congr (fun n => (bad_iff_minimum_in_stage j n).symm) X

def OrbitTail (Y n : ℕ) : Prop := 0 < n ∧ ∀ k : ℕ, Y < orbit k n

def RepresentativeTail (Y n : ℕ) : Prop := 0 < n ∧ Y < mu n

theorem representative_tail_subset_orbit_tail {Y n : ℕ}
    (hn : RepresentativeTail Y n) : OrbitTail Y n :=
  ⟨hn.1, fun k => lt_of_lt_of_le hn.2 (mu_le_orbit hn.1 k)⟩

theorem small_classes_subset_bad {Y n : ℕ}
    (hn : SmallClasses Y n) : Bad n :=
  (bad_iff_mu_in_dinf n).mpr hn.1

theorem bad_subset_small_or_tail (Y : ℕ) :
    ∀ n, Bad n → SmallClasses Y n ∨ OrbitTail Y n := by
  intro n hb
  by_cases hle : mu n ≤ Y
  · exact Or.inl ⟨(bad_iff_mu_in_dinf n).mp hb, hle⟩
  · exact Or.inr (representative_tail_subset_orbit_tail ⟨hb.1, by omega⟩)

theorem small_mass_le_bad (Y X : ℕ) :
    W Y X ≤ logMass Bad X :=
  logMass_mono (fun _ h => small_classes_subset_bad h) X

theorem bad_mass_split (Y X : ℕ) :
    logMass Bad X ≤ W Y X + logMass (OrbitTail Y) X :=
  (logMass_mono (bad_subset_small_or_tail Y) X).trans
    (logMass_union_le (SmallClasses Y) (OrbitTail Y) X)

/-- A uniform logarithmic tail input of the strength used from Tao.
No specific exponent or uniformity claim is asserted without this argument. -/
structure TaoTailInput where
  error : ℕ → ℝ
  nonnegative : ∀ Y, 0 ≤ error Y
  vanishes : Tendsto error atTop (𝓝 0)
  bound : ∀ Y X : ℕ, 2 ≤ Y → 2 ≤ X → logMass (OrbitTail Y) X ≤ error Y

theorem tao_error_small (tao : TaoTailInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℕ, 2 ≤ Y ∧ tao.error Y < ε := by
  have he : ∀ᶠ Y in atTop, tao.error Y < ε :=
    (tendsto_order.mp tao.vanishes).2 ε hε
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp he
  exact ⟨max Y₀ 2, le_max_right _ _, hY₀ _ (le_max_left _ _)⟩

theorem bad_mass_tail_bound (tao : TaoTailInput) {Y X : ℕ} (hY : 2 ≤ Y) (hX : 2 ≤ X) :
    0 ≤ logMass Bad X - W Y X ∧ logMass Bad X - W Y X ≤ tao.error Y := by
  have hlo := small_mass_le_bad Y X
  have hhi := bad_mass_split Y X
  have ht := tao.bound Y X hY hX
  constructor <;> linarith

/-- Remaining project estimate: every fixed finite window has zero lower mass. -/
def FiniteClassNull : Prop := ∀ Y : ℕ, 2 ≤ Y → LowerZero (W Y)

theorem finite_class_null_implies_bad_null (tao : TaoTailInput) (finite_mass : FiniteClassNull) : LowerLogZero Bad := by
  intro ε hε X₀
  obtain ⟨Y, hY, htail⟩ := tao_error_small tao (show 0 < ε / 2 by linarith)
  obtain ⟨X, hX, hX2, hsmall⟩ := finite_mass Y hY (ε / 2) (by linarith) X₀
  refine ⟨X, hX, hX2, ?_⟩
  have hsplit := (bad_mass_tail_bound tao hY hX2).2
  linarith

theorem bad_null_implies_finite_class_null (hbad : LowerLogZero Bad) : FiniteClassNull := by
  intro Y _ ε hε X₀
  obtain ⟨X, hX, hX2, hsmall⟩ := hbad ε hε X₀
  exact ⟨X, hX, hX2, lt_of_le_of_lt (small_mass_le_bad Y X) hsmall⟩

theorem finite_class_null_iff_bad_null (tao : TaoTailInput) : FiniteClassNull ↔ LowerLogZero Bad :=
  ⟨finite_class_null_implies_bad_null tao,
    bad_null_implies_finite_class_null ⟩

end ConditionalClosure
