import RHRed.GIGAGP.M149Proof.Simulation
import RHRed.GIGAGP.M149Proof.Copy
import RHRed.GIGAGP.M149Proof.Trial

/-! The 149-state binary table follows the comparison program on a blank tape. -/
set_option autoImplicit false
namespace GPArithmetic.M149.Machine

theorem implements : ImplementsPasses := by
  intro q hq
  exact Symbolic.microcode q hq
    (fun r x y a n p => Symbolic.testPrime q r x y a n p hq)
    (fun r x y a n p => Symbolic.testComposite q r x y a n p hq)

theorem blank_nonhalt_iff_allGIGA : (¬ HaltsOnBlank) ↔ AllGIGA :=
  nonhalt_iff_allGIGA implements

theorem blank_nonhalt_iff_comparisons : (¬ HaltsOnBlank) ↔ Comparisons :=
  blank_nonhalt_iff_allGIGA.trans comparisons_iff_allGIGA.symm

theorem blank_halt_iff_program : HaltsOnBlank ↔ Program.Halts := by
  exact not_iff_not.mp (blank_nonhalt_iff_allGIGA.trans Program.nonhalt_iff_allGIGA.symm)

#print axioms implements
#print axioms blank_nonhalt_iff_allGIGA
#print axioms blank_halt_iff_program
end GPArithmetic.M149.Machine
