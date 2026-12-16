import CX_01_OZDI.Spine.R04f_WeightedDerivation

noncomputable section
namespace CX01OZDI

-- Candidate proofs; no elaboration performed.
theorem weightedCoordinate_mul (h : OZDI.Statement) (w : Index → Kodd) (a b : Kodd) :
    weightedCoordinate h w (a*b) = a * weightedCoordinate h w b + b * weightedCoordinate h w a := by
  classical
  obtain ⟨s, hs⟩ := common_coordinate_support h a b
  have ha := fun i hi => (hs i hi).1
  have hb := fun i hi => (hs i hi).2
  have hab : ∀ i, i ∉ s → coordinateDerivation h i (a*b) = 0 := by
    intro i hi
    rw [Derivation.leibniz, ha i hi, hb i hi]
    simp
  rw [weightedCoordinate_eq_sum h w _ s hab, weightedCoordinate_eq_sum h w _ s ha,
    weightedCoordinate_eq_sum h w _ s hb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  ring

theorem weightedCoordinate_smul (h : OZDI.Statement) (w : Index → Kodd) (q : ℚ) (a : Kodd) :
    weightedCoordinate h w (q • a) = q • weightedCoordinate h w a := by
  classical
  obtain ⟨s, hs⟩ := common_coordinate_support h a a
  have ha := fun i hi => (hs i hi).1
  have hqa : ∀ i, i ∉ s → coordinateDerivation h i (q • a) = 0 := by
    intro i hi
    rw [show coordinateDerivation h i (q • a) = q • coordinateDerivation h i a from (coordinateDerivation h i).toLinearMap.map_smul q a, ha i hi, smul_zero]
  rw [weightedCoordinate_eq_sum h w _ s hqa, weightedCoordinate_eq_sum h w _ s ha,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show coordinateDerivation h i (q • a) = q • coordinateDerivation h i a from (coordinateDerivation h i).toLinearMap.map_smul q a]
  simp only [Algebra.smul_def]
  ring

theorem weightedCoordinate_one (h : OZDI.Statement) (w : Index → Kodd) :
    weightedCoordinate h w 1 = 0 := by
  classical
  rw [weightedCoordinate_eq_sum h w _ ∅]
  · simp
  · intro i hi
    simp

def weightedDerivation (h : OZDI.Statement) (w : Index → Kodd) : Derivation ℚ Kodd Kodd where
  toLinearMap := {
    toFun := weightedCoordinate h w
    map_add' := weightedCoordinate_add h w
    map_smul' := weightedCoordinate_smul h w }
  map_one_eq_zero' := weightedCoordinate_one h w
  leibniz' := by
    intro a b
    simpa [Algebra.smul_def] using weightedCoordinate_mul h w a b

theorem weightedDerivation_jet (h : OZDI.Statement) (w : Index → Kodd) (j : Index) :
    weightedDerivation h w (nativeJet j) = w j := weightedCoordinate_jet h w j

def arithmeticShift (h : OZDI.Statement) (r : ℕ) : Derivation ℚ Kodd Kodd :=
  weightedDerivation h (fun i => nativeJet (i.1+r, i.2))

def derivativeShift (h : OZDI.Statement) : Derivation ℚ Kodd Kodd :=
  weightedDerivation h (fun i => nativeJet (i.1, i.2+1))

theorem arithmeticShift_jet (h : OZDI.Statement) (r : ℕ) (i : Index) :
    arithmeticShift h r (nativeJet i) = nativeJet (i.1+r, i.2) := weightedDerivation_jet h _ i

theorem derivativeShift_jet (h : OZDI.Statement) (i : Index) :
    derivativeShift h (nativeJet i) = nativeJet (i.1, i.2+1) := weightedDerivation_jet h _ i

end CX01OZDI
