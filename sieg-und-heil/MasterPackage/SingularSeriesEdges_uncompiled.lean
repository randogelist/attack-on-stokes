import MasterPackage.AffineTailTwinReductionV30
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology

namespace MasterPackage.SingularSeriesEdges_uncompiled

open ChallengerDefinitions ArithmeticSpecialisations AffineTailTwinReductionV30

/-!
SOURCE ONLY — UNCOMPILED. No new axiom.
For an admissible affine system, each literal local factor is positive.
A summable deviation from one supplies both multiplicability and strictly
positive product. The distinguished twin system has an explicit local root
formula, which yields a square-summable deviation without RH.
The general all-affine deviation estimate is not asserted here.
-/

theorem localRootCount_lt_of_admissible
    (S : FiniteAffineSystem) (hS : S.Admissible)
    (p : ℕ) (hp : p.Prime) : S.localRootCount p < p := by
  classical
  obtain ⟨r, hr, hgood⟩ := hS p hp
  have hrange : r ∈ Finset.range p := Finset.mem_range.mpr hr
  have hsub :
      ((Finset.range p).filter
        (fun a => ∃ L ∈ S.forms, L.eval a % p = 0)) ⊆
        (Finset.range p).erase r := by
    intro a ha
    obtain ⟨har, L, hL, hzero⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_erase.mpr ⟨?_, har⟩
    intro heq
    subst a
    exact hgood L hL hzero
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hrange, Finset.card_range] at hcard
  unfold FiniteAffineSystem.localRootCount
  omega

theorem singularFactor_pos_of_admissible
    (S : FiniteAffineSystem) (hS : S.Admissible) (p : ℕ) :
    0 < S.singularFactor p := by
  by_cases hp : p.Prime
  · rw [FiniteAffineSystem.singularFactor, if_pos hp]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp0 : 0 < (p : ℝ) := by linarith
    have hroot : (S.localRootCount p : ℝ) < (p : ℝ) := by
      exact_mod_cast localRootCount_lt_of_admissible S hS p hp
    have hnum : 0 < 1 - (S.localRootCount p : ℝ) / (p : ℝ) := by
      apply sub_pos.mpr
      exact (div_lt_iff₀ hp0).2 (by simpa using hroot)
    have hden : 0 < 1 - 1 / (p : ℝ) := by
      apply sub_pos.mpr
      exact (div_lt_iff₀ hp0).2 (by simpa using hp1)
    exact div_pos hnum (pow_pos hden _)
  · simp [FiniteAffineSystem.singularFactor, hp]

/-- A concrete analytic criterion, stronger than Multipliable alone. -/
def AffineSummableDeviations : Prop :=
  ∀ S : FiniteAffineSystem, S.Eligible →
    Summable (fun p : ℕ => S.singularFactor p - 1)

theorem singularSeries_pos_and_converges_of_deviations
    (S : FiniteAffineSystem) (hS : S.Admissible)
    (hdev : Summable (fun p : ℕ => S.singularFactor p - 1)) :
    0 < S.singularSeries ∧ S.SingularSeriesConverges := by
  have hlog : Summable (fun p : ℕ => Real.log (S.singularFactor p)) := by
    apply (Real.summable_log_one_add_of_summable hdev).congr
    intro p
    have heq : 1 + (S.singularFactor p - 1) = S.singularFactor p := by ring
    simp only [heq]
  have hpos := singularFactor_pos_of_admissible S hS
  constructor
  · unfold FiniteAffineSystem.singularSeries
    rw [← Real.rexp_tsum_eq_tprod hpos hlog]
    exact Real.exp_pos _
  · exact Real.multipliable_of_summable_log hpos hlog

theorem affine_deviations_supply_positive_series
    (D : AffineSummableDeviations) :
    ∀ S : FiniteAffineSystem, S.Eligible →
      0 < S.singularSeries ∧ S.SingularSeriesConverges := by
  intro S hS
  exact singularSeries_pos_and_converges_of_deviations S hS.2.2 (D S hS)

/-- A convenient global inverse-square sufficient estimate. A finite exceptional
set can be absorbed into the system-dependent constant. -/
theorem deviations_summable_of_square_bound
    (S : FiniteAffineSystem) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ p : ℕ, |S.singularFactor p - 1| ≤ C / (p : ℝ)^2) :
    Summable (fun p : ℕ => S.singularFactor p - 1) := by
  have hs : Summable (fun p : ℕ => 1 / (p : ℝ)^2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  apply (hs.mul_left C).of_norm_bounded
  intro p
  simpa only [Real.norm_eq_abs, mul_one_div] using hbound p

abbrev twinSystem : FiniteAffineSystem := (pairPattern 2).toAffineSystem

theorem twin_forms :
    twinSystem.forms = ({⟨1, 0⟩, ⟨1, 2⟩} : Finset AffineForm) := by
  simp [twinSystem, pairPattern, ShiftPattern.toAffineSystem]

theorem twin_forms_card : twinSystem.forms.card = 2 := by
  rw [twin_forms]
  simp

/-- At p=2 the two roots coincide; at p>2 they are 0 and p-2. -/
theorem twin_localRootCount (p : ℕ) (hp : 2 ≤ p) :
    twinSystem.localRootCount p = ({0, p - 2} : Finset ℕ).card := by
  classical
  unfold FiniteAffineSystem.localRootCount
  have heq :
      ((Finset.range p).filter
        (fun r => ∃ L ∈ twinSystem.forms, L.eval r % p = 0)) =
      ({0, p - 2} : Finset ℕ) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, twin_forms,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, L, hL, hz⟩
      rcases hL with hL | hL
      · subst L
        left
        simpa [AffineForm.eval, Nat.mod_eq_of_lt hr] using hz
      · subst L
        right
        simp only [AffineForm.eval, one_mul] at hz
        by_cases hlt : r + 2 < p
        · rw [Nat.mod_eq_of_lt hlt] at hz
          omega
        · have hs : r + 2 - p < p := by omega
          have hrw : r + 2 = p + (r + 2 - p) := by omega
          rw [hrw, Nat.add_comm p (r + 2 - p),
            Nat.add_mod_right, Nat.mod_eq_of_lt hs] at hz
          omega
    · intro hr
      rcases hr with rfl | rfl
      · refine ⟨by omega, ⟨⟨1, 0⟩, Or.inl rfl, ?_⟩⟩
        simp [AffineForm.eval]
      · refine ⟨by omega, ⟨⟨1, 2⟩, Or.inr rfl, ?_⟩⟩
        have hsum : p - 2 + 2 = p := by omega
        simp [AffineForm.eval, hsum]
  rw [heq]

theorem twin_localRootCount_gt_two (p : ℕ) (hp : 2 < p) :
    twinSystem.localRootCount p = 2 := by
  rw [twin_localRootCount p (by omega)]
  have hne : (0 : ℕ) ≠ p - 2 := by omega
  simp [hne]

theorem twin_factor_two : twinSystem.singularFactor 2 = 2 := by
  have hroot : twinSystem.localRootCount 2 = 1 := by
    rw [twin_localRootCount 2 (by decide)]
    norm_num
  rw [FiniteAffineSystem.singularFactor, if_pos (by decide : Nat.Prime 2),
    hroot, twin_forms_card]
  norm_num

theorem twin_factor_of_prime_gt_two (p : ℕ) (hp : p.Prime) (hp2 : 2 < p) :
    twinSystem.singularFactor p = 1 - 1 / ((p : ℝ) - 1)^2 := by
  rw [FiniteAffineSystem.singularFactor, if_pos hp,
    twin_localRootCount_gt_two p hp2, twin_forms_card]
  have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hd : 1 - 1 / (p : ℝ) ≠ 0 := by
    have hlt : 1 / (p : ℝ) < 1 :=
      (div_lt_iff₀ (by linarith : 0 < (p : ℝ))).2 (by linarith)
    linarith
  push_cast
  field_simp [hp0, hp1, hd] <;> ring

theorem twin_factor_inverse_square_bound (p : ℕ) :
    |twinSystem.singularFactor p - 1| ≤ 4 / (p : ℝ)^2 := by
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst p
      rw [twin_factor_two]
      norm_num
    · have hpgt : 2 < p := by have := hp.two_le; omega
      rw [twin_factor_of_prime_gt_two p hp hpgt]
      have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hpgt
      have hpPos : 0 < (p : ℝ) := by linarith
      have hpMinusOnePos : 0 < (p : ℝ) - 1 := by linarith
      have hden : 0 < ((p : ℝ) - 1)^2 := sq_pos_of_pos hpMinusOnePos
      have hpden : 0 < (p : ℝ)^2 := sq_pos_of_pos hpPos
      have heq : 1 - 1 / ((p : ℝ) - 1)^2 - 1 =
          -(1 / ((p : ℝ) - 1)^2) := by ring
      rw [heq, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / ((p : ℝ) - 1)^2)]
      apply (div_le_div_iff₀ hden hpden).2
      have hm : 0 ≤ ((p : ℝ) - 2) * (3 * (p : ℝ) - 2) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
  · simp [FiniteAffineSystem.singularFactor, hp] <;> positivity

theorem TWIN_SINGULAR_SERIES_POS_AND_CONVERGES :
    0 < (pairPattern 2).singularSeries ∧
      (pairPattern 2).SingularSeriesConverges := by
  exact singularSeries_pos_and_converges_of_deviations twinSystem
    twinPair_admissible
    (deviations_summable_of_square_bound twinSystem 4 (by norm_num)
      twin_factor_inverse_square_bound)

end MasterPackage.SingularSeriesEdges_uncompiled
