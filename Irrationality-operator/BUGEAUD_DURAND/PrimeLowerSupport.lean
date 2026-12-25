import BUGEAUD_DURAND.PrimeFrostman
import BUGEAUD_DURAND.PrimeRealSupport
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Prime-only transport of the existing verified LowerSupport donor.
The selected hit law is restricted to prime denominators; no quantitative
prime occupancy premise is asserted here.

 Actual lower-dimension support capstone for a finite-hit schedule.
No assumed dimension, measure support or irrationality of individual seeds.
Source-only PreLean: verification must await the joined capstone. -/
namespace BugeaudDurand.PrimeLowerSupport

open Set Filter MeasureTheory
open scoped ENNReal NNReal
open BugeaudDurand.Prefix BugeaudDurand.Seed BugeaudDurand.PrimeHitSeed
open BugeaudDurand.Cover BugeaudDurand.PrimePrefixLaw
open BugeaudDurand.WeightedFlow BugeaudDurand.PrimeGoodTail
open BugeaudDurand.PrimeGrid BugeaudDurand.PrimeFrostman BugeaudDurand.PrimeRealSupport

open BugeaudDurand.PrimeHitSandwich

noncomputable section

theorem BD_witness_event_measurable (t : ℝ) (pq : ℤ × ℤ) :
    MeasurableSet {x : ℝ | pq ∈ rationalWitnesses x t} := by
  by_cases hg : 0 < pq.2 ∧ Int.gcd pq.1 pq.2 = 1
  · have he : {x : ℝ | pq ∈ rationalWitnesses x t} =
        {x : ℝ | |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ)^(-t)} := by
      ext x
      simp [rationalWitnesses,hg.1,hg.2]
    rw [he]
    exact (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).measurableSet
  · have he : {x : ℝ | pq ∈ rationalWitnesses x t} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, rationalWitnesses, Set.mem_empty_iff_false]
      exact iff_false_intro fun h => hg ⟨h.1,h.2.1⟩
    rw [he]
    exact MeasurableSet.empty

/-- Countable intersection of countable unions, with no bound assumed
on the sizes of the witnessing denominators. -/
theorem BD_infinite_witness_event (t : ℝ) :
    {x : ℝ | (rationalWitnesses x t).Infinite} =
      ⋂ F : Finset (ℤ × ℤ), ⋃ pq : ℤ × ℤ,
        if pq ∈ F then ∅ else {x | pq ∈ rationalWitnesses x t} := by
  classical
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_iUnion]
  constructor
  · intro hx F
    obtain ⟨pq,hpq,hn⟩ := hx.exists_notMem_finset F
    exact ⟨pq,by simp [hn,hpq]⟩
  · intro hx
    by_contra h
    have hf : (rationalWitnesses x t).Finite := Classical.byContradiction h
    obtain ⟨pq,hpq⟩ := hx hf.toFinset
    by_cases hm : pq ∈ hf.toFinset
    · simp [hm] at hpq
    · have hp : pq ∈ rationalWitnesses x t := by simpa [hm] using hpq
      exact hm (hf.mem_toFinset.mpr hp)

theorem BD_infinite_witness_measurable (t : ℝ) :
    MeasurableSet {x : ℝ | (rationalWitnesses x t).Infinite} := by
  classical
  rw [BD_infinite_witness_event]
  apply MeasurableSet.iInter
  intro F
  apply MeasurableSet.iUnion
  intro pq
  split
  · exact MeasurableSet.empty
  · exact BD_witness_event_measurable t pq

def rationalRange : Set ℝ := Set.range ((↑) : ℚ → ℝ)

theorem BD_rationalRange_measurable : MeasurableSet rationalRange :=
  (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet

theorem BD_approximationSet_measurable (t : ℝ) :
    MeasurableSet (approximationSet t) := by
  change MeasurableSet (cantorSet ∩
    (rationalRangeᶜ ∩ {x : ℝ | (rationalWitnesses x t).Infinite}))
  exact isClosed_cantorSet.measurableSet.inter
    (BD_rationalRange_measurable.compl.inter (BD_infinite_witness_measurable t))

variable (S : HitSchedule)

theorem BD_rationalRange_null (s : ℝ) (hs : 0 < s) (N : ℕ) :
    restrictedRealLaw S s N rationalRange = 0 := by
  have he : rationalRange = ⋃ q : ℚ, ({(q : ℝ)} : Set ℝ) := by
    ext x
    simp [rationalRange, eq_comm]
  rw [he]
  apply le_antisymm _ zero_le
  calc
    _ ≤ ∑' q : ℚ, restrictedRealLaw S s N {(q : ℝ)} := measure_iUnion_le _
    _ = 0 := by simp [BD_restricted_real_singleton_zero S s hs N]

theorem BD_restricted_real_total (s : ℝ) (N : ℕ) :
    restrictedRealLaw S s N Set.univ =
      seedMeasure (hitPlan S) (goodTail S s N) := by
  rw [restrictedRealLaw, Measure.map_apply (BD_measurable_realValue S) MeasurableSet.univ,
    Set.preimage_univ, restrictedLaw, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]

/-- Every path outside the actual approximation set belongs to the rational
exception. The rational exception has zero mass by the derived grid bound. -/
theorem BD_approximation_complement_null (s : ℝ) (hs : 0 < s) (N : ℕ)
    (t : ℝ) (ht : 0 < t)
    (hQ : ∀ j, 0 < S.shell j)
    (hgap : ∀ j, 2*S.shell j ≤ S.shell (j+1))
    (hscale : ∀ j, ((S.c : ℝ)+1)*cylinderRadius (S.depth (j+1)) <
      (2*(S.shell j : ℝ))^(-t)) :
    restrictedRealLaw S s N (approximationSet t)ᶜ = 0 := by
  have hsub : realValue S ⁻¹' (approximationSet t)ᶜ ⊆
      realValue S ⁻¹' rationalRange := by
    intro z hz
    by_contra hn
    have hi : Irrational (realValue S z) := hn
    exact hz (BD_realValue_mem_approximationSet S z t ht hi hQ hgap hscale)
  apply le_antisymm _ zero_le
  calc
    _ = restrictedLaw S s N (realValue S ⁻¹' (approximationSet t)ᶜ) := by
      rw [restrictedRealLaw, Measure.map_apply (BD_measurable_realValue S)
        (BD_approximationSet_measurable t).compl]
    _ ≤ restrictedLaw S s N (realValue S ⁻¹' rationalRange) := measure_mono hsub
    _ = restrictedRealLaw S s N rationalRange := by
      rw [restrictedRealLaw, Measure.map_apply (BD_measurable_realValue S)
        BD_rationalRange_measurable]
    _ = 0 := BD_rationalRange_null S s hs N

theorem BD_actual_approximation_mass_positive (s : ℝ) (hs : 0 < s) (N : ℕ)
    (t : ℝ) (ht : 0 < t)
    (hQ : ∀ j, 0 < S.shell j)
    (hgap : ∀ j, 2*S.shell j ≤ S.shell (j+1))
    (hscale : ∀ j, ((S.c : ℝ)+1)*cylinderRadius (S.depth (j+1)) <
      (2*(S.shell j : ℝ))^(-t))
    (hGood : 0 < seedMeasure (hitPlan S) (goodTail S s N)) :
    0 < restrictedRealLaw S s N (approximationSet t) := by
  let ν := restrictedRealLaw S s N
  let A := approximationSet t
  have htot : 0 < ν Set.univ := by rw [BD_restricted_real_total]; exact hGood
  have hz : ν Aᶜ = 0 := BD_approximation_complement_null S s hs N t ht hQ hgap hscale
  have hle : ν Set.univ ≤ ν A := by
    calc
      _ = ν (A ∪ Aᶜ) := by rw [Set.union_compl_self]
      _ ≤ ν A + ν Aᶜ := measure_union_le _ _
      _ = ν A := by rw [hz,add_zero]
  exact htot.trans_le hle

/-- The arithmetic collision and scale inputs now imply the actual lower
dimension, with no separately supplied analytic receiver hypothesis. -/
theorem BD_lower_from_schedule (s u v K t : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hsv : s < v) (hvu : v ≤ u)
    (hK : 0 ≤ K) (ht : 0 < t)
    (hQ : ∀ j, 0 < S.shell j)
    (hgap : ∀ j, 2*S.shell j ≤ S.shell (j+1))
    (hscale : ∀ j, ((S.c : ℝ)+1)*cylinderRadius (S.depth (j+1)) <
      (2*(S.shell j : ℝ))^(-t))
    (hLocal : ∀ j (w : Word (S.depth j)),
      LocalCollisionEstimate (stepLE S j) (primeHitMultiplicity (S.shell j) S.c) w u K)
    (hslack : ∀ j, K ≤ weight (S.depth j) (S.depth (j+1)) (u-v)) :
    ENNReal.ofReal s ≤ dimH (approximationSet t) := by
  have hsum := BD_actual_collision_summable S u v s K hsv hvu hK hLocal hslack
  obtain ⟨N,hN⟩ := BD_exists_goodTail_positive S s hsum
  have hp := BD_actual_approximation_mass_positive S s hs N t ht hQ hgap hscale hN
  have hH := BD_hausdorff_positive_from_mass S s hs hs1 N (approximationSet t) hp
  let d : ℝ≥0 := ⟨s,hs.le⟩
  have hd : Measure.hausdorffMeasure (d : ℝ) (approximationSet t) ≠ 0 := ne_of_gt hH
  have hdim := le_dimH_of_hausdorffMeasure_ne_zero (d := d) hd
  rw [← ENNReal.ofReal_coe_nnreal] at hdim
  exact hdim

#print axioms BD_approximationSet_measurable
#print axioms BD_rationalRange_null
#print axioms BD_approximation_complement_null
#print axioms BD_lower_from_schedule

end
end BugeaudDurand.PrimeLowerSupport
