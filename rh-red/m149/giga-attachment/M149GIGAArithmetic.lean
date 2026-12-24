import M149.Search
import RHRed.GIGAGP.M149

/-! PreLean: attach the literal 149-state blank-tape proof to the singleton
GIGA encoding. No imports of M149.Conclusion or its finite native certificate. -/
set_option autoImplicit false

namespace M149GIGAAttachment

theorem comparisons_eq :
    _root_.M149.Comparisons = GPArithmetic.M149.Comparisons := rfl

theorem blank_iff_allGIGA :
    (¬ _root_.M149.Halts _root_.M149.blank) ↔ GPArithmetic.M149.AllGIGA := by
  have h : (¬ _root_.M149.Halts _root_.M149.blank) ↔
      GPArithmetic.M149.Comparisons := _root_.M149.blank_iff_comparisons
  exact h.trans GPArithmetic.M149.comparisons_iff_allGIGA

#print axioms M149GIGAAttachment.comparisons_eq
#print axioms M149GIGAAttachment.blank_iff_allGIGA
end M149GIGAAttachment
