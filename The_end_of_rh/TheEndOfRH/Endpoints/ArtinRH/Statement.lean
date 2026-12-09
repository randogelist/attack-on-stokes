import TheEndOfRH.Core.Family

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Signed local orders of the realized finite-image Artin functions.
Positive orders denote zeros and negative orders denote poles.
Actual meromorphic order identification is a realization obligation. -/
structure ArtinOrderFamily where
  Object : Type
  signedOrder : Object → ℂ → ℤ

/-- Strong open-strip Artin endpoint: neither zeros nor poles off the line.
Does not assert Artin holomorphy or exclude poles ON the line. -/
def FINITE_IMAGE_ARTIN_RH (A : ArtinOrderFamily) : Prop :=
  ∀ L ρ, InCriticalStrip ρ → A.signedOrder L ρ ≠ 0 →
    ρ.re = (1 : ℝ) / 2

end TheEndOfRH
