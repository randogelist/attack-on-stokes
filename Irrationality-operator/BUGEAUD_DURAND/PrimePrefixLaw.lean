import BUGEAUD_DURAND.ContractionPrelean
import BUGEAUD_DURAND.PrimeRealSupport
import BUGEAUD_DURAND.PrimeSeedRecurrence

/-! Prime-only transport of the existing verified PrefixLaw donor.
The selected hit law is restricted to prime denominators; no quantitative
prime occupancy premise is asserted here.

 Exact arbitrary-depth prefix probabilities of the actual seed law,
their quadratic collision recurrence, and geometric summability.
Source-only prelean. -/

namespace BugeaudDurand.PrimePrefixLaw

open Set MeasureTheory
open scoped ENNReal BigOperators
open BugeaudDurand.Prefix BugeaudDurand.Flow BugeaudDurand.Seed
open BugeaudDurand.PrimeHitSeed BugeaudDurand.PrimeSeedRecurrence
open BugeaudDurand.WeightedFlow BugeaudDurand.Contraction

open BugeaudDurand.PrimeHitSandwich

noncomputable section

variable (S : HitSchedule)

def codePrefix (u : SeedSpace (hitPlan S)) (n : ℕ) : Word n :=
  BugeaudDurand.Cover.wordOfDigits (digits S u) n

def codeCylinder (n : ℕ) (w : Word n) : Set (SeedSpace (hitPlan S)) :=
  {u | codePrefix S u n = w}

def prefixProbability (n : ℕ) (w : Word n) : ENNReal :=
  seedMeasure (hitPlan S) (codeCylinder S n w)

def prefixLawMass (n : ℕ) (w : Word n) : ℝ :=
  (prefixProbability S n w).toReal

def prefixCollision (n : ℕ) : ℝ := ∑ w : Word n, (prefixLawMass S n w)^2

theorem BD_codePrefix_restrict (u : SeedSpace (hitPlan S)) {n j : ℕ}
    (hn : n ≤ S.depth j) :
    codePrefix S u n = restrictWord hn (path (hitPlan S) u j) := by
  rw [← BD_wordOfDigits_path S u j]
  funext i
  rfl

theorem BD_prefix_event_eq_union {n j : ℕ} (hn : n ≤ S.depth j)
    (w : Word n) :
    codeCylinder S n w =
      ⋃ a ∈ extensions hn w, {u | path (hitPlan S) u j = a} := by
  classical
  ext u
  change codePrefix S u n = w ↔ _
  rw [BD_codePrefix_restrict S u hn]
  constructor
  · intro hu
    refine Set.mem_iUnion.mpr ⟨path (hitPlan S) u j, ?_⟩
    exact Set.mem_iUnion.mpr ⟨(BD_mem_extensions hn w _).mpr hu,rfl⟩
  · intro hu
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp hu
    obtain ⟨he,hp⟩ := Set.mem_iUnion.mp ha
    rw [hp]
    exact (BD_mem_extensions hn w a).mp he

theorem BD_codeCylinder_measurable (n : ℕ) (w : Word n) :
    MeasurableSet (codeCylinder S n w) := by
  rw [BD_prefix_event_eq_union S (j := n) (BD_depth_ge S n) w]
  exact MeasurableSet.iUnion (fun a =>
    MeasurableSet.iUnion (fun _ => BD_measurable_path_event S n a))

theorem BD_prefix_probability_sum {n j : ℕ} (hn : n ≤ S.depth j)
    (w : Word n) :
    prefixProbability S n w = ∑ a ∈ extensions hn w, stageProbability S j a := by
  classical
  unfold prefixProbability stageProbability
  rw [BD_prefix_event_eq_union S hn w]
  apply measure_biUnion_finset
  · intro a ha b hb hab
    refine Set.disjoint_left.mpr ?_
    intro u hua hub
    exact hab (hua.symm.trans hub)
  · intro a ha
    exact BD_measurable_path_event S j a

theorem BD_prefix_mass_sum {n j : ℕ} (hn : n ≤ S.depth j) (w : Word n) :
    prefixLawMass S n w = realPrefixMass hn (stageMass S j) w := by
  classical
  unfold prefixLawMass realPrefixMass stageMass
  rw [BD_prefix_probability_sum S hn w, ENNReal.toReal_sum]
  intro a ha
  unfold stageProbability
  exact measure_ne_top _ _

theorem BD_prefix_stage_mass (j : ℕ) (w : Word (S.depth j)) :
    prefixLawMass S (S.depth j) w = stageMass S j w := by
  rw [BD_prefix_mass_sum S (le_rfl : S.depth j ≤ S.depth j),
    BD_realPrefix_terminal]

theorem BD_prefix_collision_intermediate (j n : ℕ)
    (hlo : S.depth j ≤ n) (hhi : n ≤ S.depth (j+1)) :
    prefixCollision S n =
       liftedCollisionAt (stepLE S j)
          (primeHitMultiplicity (S.shell j) S.c) (stageMass S j) n := by
  unfold prefixCollision liftedCollisionAt
  rw [dif_pos hhi]
  apply Finset.sum_congr rfl
  intro w hw
  rw [BD_prefix_mass_sum S hhi w]
  congr 1
  unfold realPrefixMass
  apply Finset.sum_congr rfl
  intro a ha
  exact BD_stageMass_lift S j a

theorem BD_prefixCollision_nonneg (n : ℕ) : 0 ≤ prefixCollision S n := by
  unfold prefixCollision
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem BD_prefixCollision_zero : prefixCollision S 0 = 1 := by
  classical
  have hw (w : Word 0) : codeCylinder S 0 w = Set.univ := by
    ext u
    simp only [codeCylinder, Set.mem_setOf, Set.mem_univ, iff_true]
    funext i
    exact Fin.elim0 i
  have hm (w : Word 0) : prefixLawMass S 0 w = 1 := by
    simp [prefixLawMass, prefixProbability, hw]
  unfold prefixCollision
  simp [hm]

/-- Every intermediate exact prefix collision is controlled by WX-B3.
All objects in hLocal are the literal arithmetic hit counts. -/
theorem BD_prefix_collision_block (u K : ℝ)
    (hLocal : ∀ j (w : Word (S.depth j)),
      LocalCollisionEstimate (stepLE S j) (primeHitMultiplicity (S.shell j) S.c) w u K) :
    ∀ j n, S.depth j ≤ n → n ≤ S.depth (j+1) →
      weight (S.depth j) n u * prefixCollision S n ≤ K * prefixCollision S (S.depth j) := by
  classical
  intro j n hlo hhi
  rw [BD_prefix_collision_intermediate S j n hlo hhi]
  have hsum := BD_global_weighted_collision (stepLE S j)
    (primeHitMultiplicity (S.shell j) S.c) (stageMass S j) u K (hLocal j)
  have hsingle :=
    Finset.single_le_sum
      (f := fun k => weight (S.depth j) k u *
        liftedCollisionAt (stepLE S j) (primeHitMultiplicity (S.shell j) S.c) (stageMass S j) k)
      (fun k _ => mul_nonneg (BD_weight_pos _ _ _).le
        (BD_lifted_collision_nonneg _ _ _ _))
      (Finset.mem_Icc.mpr ⟨hlo,hhi⟩)
  have he : prefixCollision S (S.depth j) =
      ∑ w : Word (S.depth j), (stageMass S j w)^2 := by
    simp only [prefixCollision, BD_prefix_stage_mass]
  rw [he]
  exact hsingle.trans hsum

/-- All mathematical stage contractions yield an explicit summable
majorant for bad-prefix probabilities. hgap is only a scale-choice
inequality, obtainable by choosing sufficiently large arithmetic shells. -/
theorem BD_actual_collision_summable (u v s K : ℝ)
    (hsv : s < v) (hvu : v ≤ u) (hK : 0 ≤ K)
    (hLocal : ∀ j (w : Word (S.depth j)),
      LocalCollisionEstimate (stepLE S j) (primeHitMultiplicity (S.shell j) S.c) w u K)
    (hgap : ∀ j, K ≤ weight (S.depth j) (S.depth (j+1)) (u-v)) :
    (∑' n, ENNReal.ofReal (weight 0 n s * prefixCollision S n)) ≠ ⊤ := by
  have hscaled := BD_all_levels_scaled_bound S.depth S.depth_strict S.depth_zero
    (prefixCollision S) (BD_prefixCollision_nonneg S) u v K hvu hK
    (le_of_eq (BD_prefixCollision_zero S)) hgap
    (BD_prefix_collision_block S u K hLocal)
  exact BD_bad_prefix_majorant_finite (prefixCollision S)
    (BD_prefixCollision_nonneg S) s v K hsv hscaled

#print axioms BD_prefix_probability_sum
#print axioms BD_prefix_mass_sum
#print axioms BD_prefix_collision_intermediate
#print axioms BD_prefix_collision_block
#print axioms BD_actual_collision_summable

end
end BugeaudDurand.PrimePrefixLaw
