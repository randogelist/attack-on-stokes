import CX_01_OZDI.Spine.R04e_LocalFiniteness

noncomputable section
namespace CX01OZDI

-- Candidate implementation; finsum API not elaborated.
theorem weightedCoordinate_eq_sum (h : OZDI.Statement) (w : Index → Kodd)
    (a : Kodd) (s : Finset Index)
    (hs : ∀ i, i ∉ s → coordinateDerivation h i a = 0) :
    weightedCoordinate h w a = ∑ i ∈ s, w i * coordinateDerivation h i a := by
  classical
  unfold weightedCoordinate
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hn
  exact hi (by simp [hs i hn])

-- A common finite support works for both inputs and their sum/product.
theorem common_coordinate_support (h : OZDI.Statement) (a b : Kodd) :
    ∃ s : Finset Index, ∀ i, i ∉ s →
      coordinateDerivation h i a = 0 ∧ coordinateDerivation h i b = 0 := by
  classical
  let sa := (coordinate_finite_support h a).toFinset
  let sb := (coordinate_finite_support h b).toFinset
  refine ⟨sa ∪ sb, ?_⟩
  intro i hi
  constructor
  · by_contra hn
    exact hi (Finset.mem_union.mpr (Or.inl (by simpa [sa, Function.support] using hn)))
  · by_contra hn
    exact hi (Finset.mem_union.mpr (Or.inr (by simpa [sb, Function.support] using hn)))

theorem weightedCoordinate_add (h : OZDI.Statement) (w : Index → Kodd) (a b : Kodd) :
    weightedCoordinate h w (a+b) = weightedCoordinate h w a + weightedCoordinate h w b := by
  classical
  obtain ⟨s, hs⟩ := common_coordinate_support h a b
  have ha := fun i hi => (hs i hi).1
  have hb := fun i hi => (hs i hi).2
  have hab : ∀ i, i ∉ s → coordinateDerivation h i (a+b) = 0 := by
    intro i hi
    rw [map_add, ha i hi, hb i hi, add_zero]
  rw [weightedCoordinate_eq_sum h w _ s hab, weightedCoordinate_eq_sum h w _ s ha,
    weightedCoordinate_eq_sum h w _ s hb, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_add, mul_add]

theorem weightedCoordinate_jet (h : OZDI.Statement) (w : Index → Kodd) (j : Index) :
    weightedCoordinate h w (nativeJet j) = w j := by
  classical
  rw [weightedCoordinate_eq_sum h w _ {j}]
  · simp [coordinateDerivation_jet]
  · intro i hi
    rw [coordinateDerivation_jet, if_neg (by simpa using hi)]

end CX01OZDI
