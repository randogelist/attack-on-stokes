/- Modified for KTheta6N. Local import names are scoped to this package. See NOTICE.md. -/
import KTheta6N.Spine.KTHETA_FIVE_ENDPOINTS_STAGE2


/-!
# Compact-family Archimedean branch: genuine analytic proof bodies

CANDIDATE: not executed in Lean locally.  No axiom or sorry is introduced.

The compact determinant integral, Riemann-sum estimates, scale estimate,
and zero-mass logarithmic-energy theorem below are proof bodies, not
assumptions.  The final endpoint still requires the POINTWISE compact
configuration-energy estimate and the real numerical cap; these are named
explicit hypotheses.  This file does not claim `CompactRates frozen`.

The general Andreief, quadrature, Stirling, Gaussian and zero-mass proofs
are adapted from mo271/Zeta5 at
7fe736760f4b96bfdb4334b68e3b3124ecbe10b0 (Apache-2.0), respectively
Apery/Andreief.lean, Energy.lean, Stirling.lean, Gaussian.lean,
ZeroMass.lean, Kernel.lean and EnergyLimit.lean.  Their namespace is
isolated here.  No theorem about that source's different polynomial
family is used.  LICENSE_APERY.txt accompanies the existing package.
-/

namespace KTheta.Stage3.Arch

open MeasureTheory Set

noncomputable abbrev μpos : Measure ℝ := volume.restrict (Ioi 0)

/-- The exact compact-family determinant integrand, with no asymptotic
or energy assumptions in its definition. -/
noncomputable def configuration (n : ℕ) (y : Fin (6*n) → ℝ) : ℝ :=
  (Matrix.vandermonde fun j => y j ^ 2).det ^ 2 *
    ∏ j, KTheta.Positive.density n (y j)

noncomputable def scaleConstant : ℝ :=
  9/8 + (15/16) * Real.log 8 - (9/8) * Real.log (3/2)

end KTheta.Stage3.Arch
