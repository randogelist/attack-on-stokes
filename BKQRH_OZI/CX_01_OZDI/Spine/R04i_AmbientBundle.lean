import CX_01_OZDI.Spine.R04h_AmbientGenerating

noncomputable section
namespace CX01OZDI

-- Candidate source; not elaborated.
theorem ambientWeighted_mul (h : OZDI.Statement) (w : Index → ℂ) (a b : Kodd) :
    ambientWeighted h w (a*b) = (a : ℂ) * ambientWeighted h w b + (b : ℂ) * ambientWeighted h w a := by
  classical
  obtain ⟨s, hs⟩ := common_coordinate_support h a b
  have ha := fun i hi => (hs i hi).1
  have hb := fun i hi => (hs i hi).2
  have hab : ∀ i, i ∉ s → coordinateDerivation h i (a*b) = 0 := by
    intro i hi
    rw [Derivation.leibniz, ha i hi, hb i hi]
    simp
  rw [ambientWeighted_eq_sum h w _ s hab, ambientWeighted_eq_sum h w _ s ha,
    ambientWeighted_eq_sum h w _ s hb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  push_cast
  ring

theorem ambientWeighted_smul (h : OZDI.Statement) (w : Index → ℂ) (q : ℚ) (a : Kodd) :
    ambientWeighted h w (q • a) = q • ambientWeighted h w a := by
  classical
  obtain ⟨s, hs⟩ := common_coordinate_support h a a
  have ha := fun i hi => (hs i hi).1
  have hqa : ∀ i, i ∉ s → coordinateDerivation h i (q • a) = 0 := by
    intro i hi
    rw [show coordinateDerivation h i (q • a) = q • coordinateDerivation h i a from (coordinateDerivation h i).toLinearMap.map_smul q a, ha i hi, smul_zero]
  rw [ambientWeighted_eq_sum h w _ s hqa, ambientWeighted_eq_sum h w _ s ha, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show coordinateDerivation h i (q • a) = q • coordinateDerivation h i a from (coordinateDerivation h i).toLinearMap.map_smul q a]
  simp [Algebra.smul_def, mul_left_comm]

theorem ambientWeighted_one (h : OZDI.Statement) (w : Index → ℂ) :
    ambientWeighted h w 1 = 0 := by
  classical
  rw [ambientWeighted_eq_sum h w _ ∅]
  · simp
  · intro i hi
    simp

def ambientDerivation (h : OZDI.Statement) (w : Index → ℂ) : Derivation ℚ Kodd ℂ where
  toLinearMap := {
    toFun := ambientWeighted h w
    map_add' := ambientWeighted_add h w
    map_smul' := ambientWeighted_smul h w }
  map_one_eq_zero' := ambientWeighted_one h w
  leibniz' := by
    intro a b
    simpa [Algebra.smul_def] using ambientWeighted_mul h w a b

def generatingDerivation (h : OZDI.Statement) (z : ℂ) : Derivation ℚ Kodd ℂ :=
  ambientDerivation h (resolventWeight z)

theorem generatingDerivation_jet (h : OZDI.Statement) (z : ℂ) (i : Index) :
    generatingDerivation h z (nativeJet i) = resolventWeight z i :=
  ambientWeighted_jet h _ i

end CX01OZDI
