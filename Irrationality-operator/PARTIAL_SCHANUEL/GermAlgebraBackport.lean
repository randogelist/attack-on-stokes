import Mathlib.Algebra.Algebra.Pi
import Mathlib.Order.Filter.Germ.Basic

/-!
# Backport: algebra structure on filter germs

Lean 4.33's pinned Mathlib has the ring and module structures on `Germ`,
but predates `Mathlib.Order.Filter.Germ.Algebra`. This small compatibility
module supplies only the algebra instance and coefficient map required by
the meromorphic function field construction.
-/

namespace Filter.Germ

variable {α R A : Type*} {l : Filter α}
  [CommSemiring R] [Semiring A] [Algebra R A]

instance instAlgebra : Algebra R (Germ l A) where
  algebraMap := (coeRingHom l).comp (algebraMap R (α → A))
  commutes' r x := inductionOn x fun f =>
    congrArg ofFun (Algebra.commutes r f)
  smul_def' r x := inductionOn x fun f =>
    congrArg ofFun (Algebra.smul_def r f)

theorem algebraMap_apply (r : R) :
    algebraMap R (Germ l A) r =
      ((algebraMap R (α → A) r : α → A) : Germ l A) := rfl

variable (R l) in
def coeAlgHom : (α → A) →ₐ[R] Germ l A where
  __ := coeRingHom l
  commutes' _ := rfl

@[simp] theorem coe_coeAlgHom :
    (coeAlgHom R l : (α → A) → Germ l A) = ofFun := rfl

end Filter.Germ