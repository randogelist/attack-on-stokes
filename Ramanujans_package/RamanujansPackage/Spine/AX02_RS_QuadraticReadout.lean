import RamanujansPackage.Spine.AX01_AHVRPNT_RS_Data

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open LanglandsAssembly.PoissonLelongTopLevel

namespace RamanujansPackage

def traceEnergy (S : SatakeDatum) (k : ℕ) : ℝ :=
  ‖∑ j : Fin S.rank, S.alpha j ^ k‖ ^ 2

/-- Actual unramified Rankin--Selberg coefficient identification. This is
standard Euler-product arithmetic for unitary cuspidal data, but its exact
realization in the supplied family is an explicit input. -/
def RSQuadraticReadout (F : RSFamily) : Prop :=
  ∀ (π : F.Representation) (v : F.Place π) (k : ℕ), 1 ≤ k →
    (F.datum π).coeff (F.prime π v ^ k) =
      traceEnergy (F.satake π v) k * Real.log (F.prime π v : ℝ)

/-- Absolute convergence and the exact logarithmic derivative on the
Euler-product half-plane are separate standard-theory identification inputs.
Neither one is asserted for arbitrary RSData. -/
def RSAbsoluteConvergence (D : RSData) : Prop :=
  ∀ σ : ℝ, 1 < σ →
    Summable (fun n : ℕ => if 2 ≤ n then
      |D.coeff n| * Real.rpow (n : ℝ) (-σ) else 0)

def RSLogDerivativeIdentity (D : RSData) : Prop :=
  ∀ s : ℂ, 1 < s.re →
    HasSum (fun n : ℕ => if 2 ≤ n then
      (D.coeff n : ℂ) * (n : ℂ) ^ (-s) else 0)
      (-(deriv D.L s / D.L s))

end RamanujansPackage
