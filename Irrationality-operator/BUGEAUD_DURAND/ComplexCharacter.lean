import BUGEAUD_DURAND.ShellCharacter
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Concrete complex cyclic character; the structural root data
are constructed from the standard primitive-root theorem. -/
namespace BugeaudDurand.ComplexCharacter

open scoped BigOperators
open BugeaudDurand.CyclicCharacter BugeaudDurand.ShellCharacter
open BugeaudDurand.Prefix BugeaudDurand.UpperShell

noncomputable section

def complexRootCharacter (M : ℕ) (hM : 0 < M) : RootCharacter ℂ M where
  z := Complex.exp (2 * (Real.pi:ℂ) * Complex.I / (M:ℂ))
  period := (Complex.isPrimitiveRoot_exp M hM.ne').pow_eq_one
  primitive := by
    intro r hr hr0 he
    have hd := (Complex.isPrimitiveRoot_exp M hM.ne').dvd_of_pow_eq_one r he
    exact (not_le_of_gt hr) (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hd)

/-- No structural character parameter remains in the complex shell
identity; the sole numerical restriction separates the residue windows. -/
theorem BD_totalHits_complex_character (t : ℝ) (j : ℕ)
    (hs : 2*2*(2*shellQ j) < 3^shellDepth t j) :
    ((3^shellDepth t j:ℕ):ℂ)*(totalHits t j:ℂ) =
      ∑ a : Word (shellDepth t j),
        ∑ q ∈ Finset.Ico (shellQ j) (2*shellQ j),
          ∑ d ∈ q.divisors,
            (ArithmeticFunction.moebius d:ℂ)*
              windowTrace (complexRootCharacter (3^shellDepth t j) (by positivity))
                (ternaryNumerator a) (q/d) 2 :=
  BD_totalHits_character t j (complexRootCharacter _ (by positivity)) hs

#print axioms complexRootCharacter
#print axioms BD_totalHits_complex_character

end
end BugeaudDurand.ComplexCharacter
