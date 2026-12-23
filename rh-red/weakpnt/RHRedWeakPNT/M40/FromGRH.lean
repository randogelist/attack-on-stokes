import RHRedWeakPNT.M40.Direct
import RHRedWeakPNT.M149.ArithmeticChecks

/-! Only the bounded comparisons use the native finite check. -/
set_option autoImplicit false
namespace GPArithmetic.M40
open GPArithmetic.M149

theorem allYes_of_grh
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates)
    (grh : DirichletLZerosOnLine) : AllYes :=
  allYes_of_grh_with_finite hh hp Check.computed_comparisons grh

theorem accepts_of_grh
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates)
    (grh : DirichletLZerosOnLine) (q n : ℕ) (hq : 2 ≤ q) :
    ∃ t, (run t (singleInput (2 ^ A q n) (B q n))).state = .yes :=
  allYes_of_grh hh hp grh q n hq

theorem no_rejection_of_grh
    (hh : HadamardIdentity) (hp : DirichletLZerosOnLine → PerronEstimates)
    (grh : DirichletLZerosOnLine) (q n : ℕ) (hq : 2 ≤ q) :
    ¬ Rejects (testInput q n) :=
  (allYes_of_grh hh hp grh q n hq).not_rejects

#print axioms blank_yes
#print axioms accepts_of_giga
#print axioms no_rejection_of_grh
#print axioms accepts_of_le
#print axioms allYes_of_grh_with_finite
#print axioms allYes_of_grh
#print axioms accepts_of_grh
end GPArithmetic.M40
