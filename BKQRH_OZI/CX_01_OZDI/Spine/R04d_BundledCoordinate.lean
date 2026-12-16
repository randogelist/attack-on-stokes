import CX_01_OZDI.Spine.R04c_NativeLaws

noncomputable section
namespace CX01OZDI

-- Candidate implementation; no local elaboration.
theorem nativeCoordinate_smul (h : OZDI.Statement) (i : Index)
    (q : ℚ) (a : Kodd) :
    nativeCoordinate i (q • a) = q • nativeCoordinate i a := by
  simp only [Algebra.smul_def]
  rw [nativeCoordinate_mul h, nativeCoordinate_rat h, mul_zero, add_zero]

def coordinateDerivation (h : OZDI.Statement) (i : Index) :
    Derivation ℚ Kodd Kodd where
  toLinearMap := {
    toFun := nativeCoordinate i
    map_add' := nativeCoordinate_add h i
    map_smul' := nativeCoordinate_smul h i }
  map_one_eq_zero' := by
    change nativeCoordinate i 1 = 0
    simpa using nativeCoordinate_rat h i 1
  leibniz' := by
    intro a b
    simpa [Algebra.smul_def] using nativeCoordinate_mul h i a b

theorem coordinateDerivation_jet (h : OZDI.Statement) (i j : Index) :
    coordinateDerivation h i (nativeJet j) = if i = j then 1 else 0 := by
  classical
  exact nativeCoordinate_jet h i j

end CX01OZDI
