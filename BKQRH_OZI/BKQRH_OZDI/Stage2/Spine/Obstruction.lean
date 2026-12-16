import BKQRH_OZDI.main
namespace BKQRH_OZDI.Stage2
theorem residue_of_failure (h : ¬ OZDI.Statement) :
    OZDI.residue = 1 / 32 := by
  simp [OZDI.residue, h]
theorem failure_of_positive_residue (h : 0 < OZDI.residue) :
    ¬ OZDI.Statement := by
  intro hs
  have hz := OZDI.residue_zero_iff.mpr hs
  linarith
end BKQRH_OZDI.Stage2
