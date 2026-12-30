import BUGEAUD_DURAND.PrimePrefixLaw
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Prime-only transport of the existing verified GoodTail donor.
The selected hit law is restricted to prime denominators; no quantitative
prime occupancy premise is asserted here.

 Source-only good-tail restriction of the actual seed probability.
Arithmetic collision summability implies a positive-mass subset on which
each sufficiently fine prefix has a uniform power mass bound. -/
namespace BugeaudDurand.PrimeGoodTail

open Set Filter MeasureTheory
open scoped ENNReal BigOperators
open BugeaudDurand.Prefix BugeaudDurand.Seed BugeaudDurand.PrimeHitSeed
open BugeaudDurand.PrimePrefixLaw BugeaudDurand.WeightedFlow
open BugeaudDurand.Contraction BugeaudDurand.Collision

open BugeaudDurand.PrimeHitSandwich

noncomputable section

variable (S : HitSchedule)

def threshold (s : ℝ) (n : ℕ) : ℝ := (weight 0 n s)⁻¹

def badWords (s : ℝ) (n : ℕ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter (fun w => threshold s n < prefixLawMass S n w)

def badSet (s : ℝ) (n : ℕ) : Set (SeedSpace (hitPlan S)) :=
  ⋃ w ∈ badWords S s n, codeCylinder S n w

def goodTail (s : ℝ) (N : ℕ) : Set (SeedSpace (hitPlan S)) :=
  ⋂ j : ℕ, (badSet S s (N+j))ᶜ

theorem BD_badSet_measurable (s : ℝ) (n : ℕ) :
    MeasurableSet (badSet S s n) := by
  unfold badSet
  exact MeasurableSet.iUnion (fun w =>
    MeasurableSet.iUnion (fun _ => BD_codeCylinder_measurable S n w))

theorem BD_goodTail_measurable (s : ℝ) (N : ℕ) :
    MeasurableSet (goodTail S s N) := by
  unfold goodTail
  exact MeasurableSet.iInter (fun j => (BD_badSet_measurable S s (N+j)).compl)

/-- Prefix probability is finite because the seed law is a probability. -/
theorem BD_prefix_mass_ofReal (n : ℕ) (w : Word n) :
    ENNReal.ofReal (prefixLawMass S n w) = prefixProbability S n w := by
  unfold prefixLawMass prefixProbability
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)

/-- Applied finite Markov inequality gives the exact bad-prefix bound. -/
theorem BD_actual_bad_bound (s : ℝ) (n : ℕ) :
    seedMeasure (hitPlan S) (badSet S s n) ≤
      ENNReal.ofReal (weight 0 n s * prefixCollision S n) := by
  classical
  have he : 0 < threshold s n := inv_pos.mpr (BD_weight_pos 0 n s)
  have hh := BD_bad_prefix_measure (seedMeasure (hitPlan S))
    (Finset.univ : Finset (Word n)) (codeCylinder S n)
    (prefixLawMass S n) (fun _ _ => ENNReal.toReal_nonneg)
    (fun w _ => (BD_prefix_mass_ofReal S n w).symm)
    (threshold s n) he
  have hset : badSet S s n =
      ⋃ i ∈ (Finset.univ : Finset (Word n)).filter (fun i => threshold s n < prefixLawMass S n i),
        codeCylinder S n i := by
    ext u
    simp [badSet,badWords]
  have heq : (∑ i : Word n, (prefixLawMass S n i)^2) / threshold s n =
      weight 0 n s * prefixCollision S n := by
    unfold threshold prefixCollision
    rw [div_inv_eq_mul,mul_comm]
  rw [hset, ← heq]
  exact hh

/-- Every good-tail point eventually avoids all bad cylinders. -/
theorem BD_goodTail_union (s : ℝ) :
    (⋃ N : ℕ, goodTail S s N) =
      {u : SeedSpace (hitPlan S) | ∃ᶠ n in atTop, u ∈ badSet S s n}ᶜ := by
  ext u
  simp only [Set.mem_iUnion, goodTail, Set.mem_iInter, Set.mem_compl_iff,
    Set.mem_setOf_eq, Filter.frequently_atTop]
  constructor
  · rintro ⟨N,hN⟩ hbad
    obtain ⟨q,hq,hqbad⟩ := hbad N
    have hh := hN (q-N)
    rw [Nat.add_sub_of_le hq] at hh
    exact hh hqbad
  · intro hn
    push_neg at hn
    obtain ⟨N,hN⟩ := hn
    exact ⟨N,fun j => hN (N+j) (Nat.le_add_right N j)⟩

/-- A positive-mass good tail follows from the actual collision sum.
It is derived by Borel-Cantelli and countable subadditivity. -/
theorem BD_exists_goodTail_positive (s : ℝ)
    (hsum : (∑' n, ENNReal.ofReal (weight 0 n s * prefixCollision S n)) ≠ ⊤) :
    ∃ N, 0 < seedMeasure (hitPlan S) (goodTail S s N) := by
  let ν := seedMeasure (hitPlan S)
  let B : Set (SeedSpace (hitPlan S)) := {u | ∃ᶠ n in atTop, u ∈ badSet S s n}
  have hB : ν B = 0 := by
    apply MeasureTheory.measure_setOfPred_frequently_eq_zero
    exact ne_top_of_le_ne_top hsum
      (ENNReal.tsum_le_tsum (BD_actual_bad_bound S s))
  by_contra! h
  have hz : ν (⋃ N, goodTail S s N) = 0 := by
    apply le_antisymm _ zero_le
    exact (measure_iUnion_le _).trans (by
      have hh : ∀ n : ℕ, ν (goodTail S s n) = 0 :=
        fun n => le_antisymm (h n) zero_le
      simp [hh])
  have hBc : ν Bᶜ = 0 := by
    rw [← BD_goodTail_union S s]
    exact hz
  have hle : (1 : ENNReal) ≤ 0 := by
    calc
      1 = ν (B ∪ Bᶜ) := by simp [ν]
      _ ≤ ν B + ν Bᶜ := measure_union_le _ _
      _ = 0 := by rw [hB,hBc,zero_add]
  exact (not_le_of_gt zero_lt_one) hle

/-- The good-tail restriction stays on the original seed space. -/
def restrictedLaw (s : ℝ) (N : ℕ) : Measure (SeedSpace (hitPlan S)) :=
  (seedMeasure (hitPlan S)).restrict (goodTail S s N)

/-- From stage N onwards every prefix cylinder of the restricted law is
bounded by the uniform power threshold. Bad cylinders have zero mass. -/
theorem BD_restricted_cylinder_bound (s : ℝ) {N n : ℕ} (hn : N ≤ n)
    (w : Word n) :
    restrictedLaw S s N (codeCylinder S n w) ≤ ENNReal.ofReal (threshold s n) := by
  classical
  by_cases hw : threshold s n < prefixLawMass S n w
  · have hdis : codeCylinder S n w ∩ goodTail S s N = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hbad : u ∈ badSet S s n := by
        apply Set.mem_iUnion.mpr
        exact ⟨w,Set.mem_iUnion.mpr ⟨by simp [badWords,hw],hu.1⟩⟩
      have hg := Set.mem_iInter.mp hu.2 (n-N)
      rw [Nat.add_sub_of_le hn] at hg
      exact hg hbad
    rw [restrictedLaw, Measure.restrict_apply (BD_codeCylinder_measurable S n w), hdis,
      measure_empty]
    exact zero_le
  · calc
      _ ≤ seedMeasure (hitPlan S) (codeCylinder S n w) :=
        Measure.restrict_le_self _
      _ = ENNReal.ofReal (prefixLawMass S n w) :=
        (BD_prefix_mass_ofReal S n w).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (le_of_not_gt hw)

#print axioms BD_actual_bad_bound
#print axioms BD_goodTail_union
#print axioms BD_exists_goodTail_positive
#print axioms BD_restricted_cylinder_bound

end
end BugeaudDurand.PrimeGoodTail
