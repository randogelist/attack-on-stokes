import Spine.PCDPhysical.SetLaw

/-! S02: exact finite set-valued marginals and finite event mass.
The proof is the finite-restriction/pushforward architecture used in
StrongMeasureman, specialized to a set-valued Bernoulli sample. -/
namespace IsingMatching.PC31Physical
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

def restrictSet {ι : Type*} (S : Finset ι) (A : Set ι) : Set S :=
  {e | e.val ∈ A}

theorem PCD_SET_RESTRICTION_MEASURABLE {ι : Type*} (S : Finset ι) :
    Measurable (restrictSet S) := by
  exact MeasurableEquiv.setOfPred.measurable.comp
    ((Finset.measurable_restrict S).comp MeasurableEquiv.setOfPred.symm.measurable)

/-- Restricting a genuine independent edge-set law gives the finite
set-Bernoulli law, not an assumed distribution. -/
theorem PCD_SET_BERNOULLI_RESTRICT {ι : Type*}
    (S : Finset ι) (p : Set.Icc (0 : ℝ) 1) :
    (setBernoulli (Set.univ : Set ι) p).map (restrictSet S) =
      setBernoulli (Set.univ : Set S) p := by
  simp only [setBernoulli_eq_map, Set.mem_univ]
  have hm1 : Measurable (fun a : ι → Prop => {i | a i}) :=
    MeasurableEquiv.setOfPred.measurable
  have hm2 : Measurable (fun a : S → Prop => {i | a i}) :=
    MeasurableEquiv.setOfPred.measurable
  rw [Measure.map_map (PCD_SET_RESTRICTION_MEASURABLE S) hm1]
  have he : restrictSet S ∘ (fun a : ι → Prop => {i | a i}) =
      (fun a : S → Prop => {i | a i}) ∘ S.restrict := rfl
  rw [he, ← Measure.map_map hm2 (Finset.measurable_restrict S)]
  rw [Measure.infinitePi_map_restrict, Measure.infinitePi_eq_pi]

theorem PCD_SET_BERNOULLI_EVENT_PULLBACK {ι : Type*}
    (S : Finset ι) (p : Set.Icc (0 : ℝ) 1)
    (U : Set (Set S)) (hU : MeasurableSet U) :
    (setBernoulli (Set.univ : Set ι) p).real (restrictSet S ⁻¹' U) =
      (setBernoulli (Set.univ : Set S) p).real U := by
  rw [← PCD_SET_BERNOULLI_RESTRICT S p,
    map_measureReal_apply (PCD_SET_RESTRICTION_MEASURABLE S) hU]

/-- Exact mass of any finite explicitly enumerated family of finite edge
configurations. Connectivity is supplied by the choice of family, not a
probability hypothesis. -/
theorem PCD_FINITE_SET_EVENT_SUM {ι : Type*} [Countable ι]
    (p : Set.Icc (0 : ℝ) 1) (S : Finset ι) (T : Finset (Finset ι))
    (hT : ∀ A ∈ T, A ⊆ S) :
    (setBernoulli (S : Set ι) p).real (⋃ A ∈ T, {(A : Set ι)}) =
      ∑ A ∈ T, (p : ℝ)^A.card * (1-(p : ℝ))^(S.card-A.card) := by
  classical
  have hd : Set.PairwiseDisjoint (↑T : Set (Finset ι))
      (fun A => ({(A : Set ι)} : Set (Set ι))) := by
    intro A hA B hB hne
    exact Set.disjoint_singleton.mpr (fun h => hne (Finset.coe_injective h))
  rw [measureReal_biUnion_finset hd (fun A _ => measurableSet_singleton _)]
  apply Finset.sum_congr rfl
  intro A hA
  exact PCD_FINITE_SET_BERNOULLI_WEIGHT p S A (hT A hA)

end IsingMatching.PC31Physical
