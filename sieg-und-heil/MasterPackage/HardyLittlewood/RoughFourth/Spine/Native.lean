import MasterPackage.HardyLittlewood.RoughFourth.Spine.Comparison
import MasterPackage.HardyLittlewood.RoughFourth.Spine.Dyadic
import MasterPackage.HardyLittlewood.RoughFourth.Spine.PairSeries
import MasterPackage.HardyLittlewood.main

/-!
# Native weighted fixed-gap law

The V31 partition separates simultaneous primes from higher prime powers.
V32 supplies the vanishing normalized contamination at the full prefix.
The argument uses the project's pairPattern and its actual Euler product.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology Classical

namespace MasterPackage.HardyLittlewood.RoughFourth

open MasterPackage.ChallengerDefinitions MasterPackage.ArithmeticSpecialisations
open MasterPackage.AffinePrimePowerStrippingV31 MasterPackage.AffinePrimePowerNativeBoundV32

def pairSeries (h : ℕ) : ℝ := (pairPattern h).singularSeries

def primePrefix (h X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, primeLog n * primeLog (n + h)

theorem primeLog_nonneg (n : ℕ) : 0 ≤ primeLog n := by
  by_cases hp : n.Prime
  · rw [primeLog, if_pos hp]
    exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · simp [primeLog, hp]

theorem primePrefix_mono (h : ℕ) : Monotone (primePrefix h) := by
  intro X Y hXY
  unfold primePrefix
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    exact Finset.mem_Icc.mpr ⟨hl, hu.trans hXY⟩
  · intro n _ _
    exact mul_nonneg (primeLog_nonneg _) (primeLog_nonneg _)

theorem primePrefix_increment (h X : ℕ) :
    (primePrefix h (2*X) - primePrefix h X) / (X : ℝ) = logMean h X := by
  have he : Finset.Icc 1 (2 * X) = Finset.Icc 1 X ∪ Finset.Ioc X (2 * X) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hd : Disjoint (Finset.Icc 1 X) (Finset.Ioc X (2 * X)) := by
    apply Finset.disjoint_left.mpr
    intro n ha hb
    exact (not_lt_of_ge (Finset.mem_Icc.mp ha).2) (Finset.mem_Ioc.mp hb).1
  unfold primePrefix logMean
  rw [he, Finset.sum_union hd, add_sub_cancel_left]

theorem log_iff_prefix (h : ℕ) (S : ℝ) :
    Tendsto (logMean h) atTop (𝓝 S) ↔
      Tendsto (fun X : ℕ => primePrefix h X / (X : ℝ)) atTop (𝓝 S) := by
  simpa only [primePrefix_increment] using
    (dyadic_iff_prefix (primePrefix h) S (primePrefix_mono h))

private theorem explicit_forms (h : ℕ) :
    (pairPattern h).toAffineSystem.forms =
      ({⟨1, 0⟩, ⟨1, h⟩} : Finset AffineForm) := by
  simp [pairPattern, ShiftPattern.toAffineSystem]

private theorem pair_at (h n : ℕ) :
    (pairPattern h).toAffineSystem.PrimePatternAt n ↔ n.Prime ∧ (n+h).Prime := by
  simp [FiniteAffineSystem.PrimePatternAt, explicit_forms, AffineForm.eval]

theorem pair_slopes (h : ℕ) : (pairPattern h).toAffineSystem.PositiveSlopes := by
  simp [FiniteAffineSystem.PositiveSlopes, explicit_forms]

theorem primePrefix_eq_mass {h : ℕ} (hh : 0 < h) (X : ℕ) :
    primePrefix h X = affinePrimePatternMass (pairPattern h).toAffineSystem 1 X := by
  unfold primePrefix affinePrimePatternMass
  refine Finset.sum_congr rfl ?_
  intro n _
  by_cases hp : n.Prime ∧ (n+h).Prime
  · rw [if_pos ((pair_at h n).mpr hp)]
    have hne : (⟨1, 0⟩ : AffineForm) ≠ ⟨1, h⟩ := by
      intro heq
      exact hh.ne (congrArg AffineForm.intercept heq)
    have hnot : (⟨1, 0⟩ : AffineForm) ∉ ({⟨1, h⟩} : Finset AffineForm) := by
      simpa only [Finset.mem_singleton] using hne
    unfold FiniteAffineSystem.mangoldtProduct
    rw [explicit_forms, Finset.prod_insert hnot, Finset.prod_singleton]
    simp only [AffineForm.eval, one_mul, add_zero, primeLog, if_pos hp.1, if_pos hp.2,
      ArithmeticFunction.vonMangoldt_apply_prime hp.1,
      ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  · rw [if_neg (mt (pair_at h n).mp hp)]
    by_cases hn : n.Prime
    · have hnh : ¬ (n+h).Prime := fun hx => hp ⟨hn, hx⟩
      simp [primeLog, hnh]
    · simp [primeLog, hn]

theorem log_iff_weighted {h : ℕ} (hh : 0 < h) (S : ℝ) :
    Tendsto (logMean h) atTop (𝓝 S) ↔
      Tendsto (fun X : ℕ => (pairPattern h).weightedCorrelation X / (X : ℝ))
        atTop (𝓝 S) := by
  rw [log_iff_prefix]
  let F := (pairPattern h).toAffineSystem
  have hs : F.PositiveSlopes := pair_slopes h
  constructor
  · intro hp
    have hc := NATIVE_AFFINE_CONTAMINATION_VANISHES F hs
    have heq : (fun X : ℕ => (pairPattern h).weightedCorrelation X / (X : ℝ)) =
        (fun X : ℕ => primePrefix h X / (X : ℝ) +
          affinePrimePowerContamination F 1 X / (X : ℝ)) := by
      funext X
      change affineTailWeightedMass F 1 X / (X : ℝ) = _
      rw [affineTailWeightedMass_decomposition, add_div, primePrefix_eq_mass hh]
    rw [heq]
    simpa only [add_zero] using hp.add hc
  · intro hw
    have hm := primePatternMass_normalized_limit F hs (σ := S) hw
    simpa only [primePrefix_eq_mass hh, F] using hm

theorem pair_nonempty (h : ℕ) : (pairPattern h).Nonempty :=
  ⟨0, by simp [pairPattern]⟩

theorem log_iff_native {h : ℕ} (hh : 0 < h) (he : 2 ∣ h) :
    Tendsto (logMean h) atTop (𝓝 (pairSeries h)) ↔ ShiftPatternLaw (pairPattern h) := by
  rw [log_iff_weighted hh]
  constructor
  · intro hw _ _
    exact ⟨pair_converges hh he, hw⟩
  · intro law
    exact (law (pair_nonempty h) (pair_admissible he)).2

end MasterPackage.HardyLittlewood.RoughFourth
