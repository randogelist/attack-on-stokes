import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.Definitions_uncompiled
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalAverage

set_option autoImplicit false
noncomputable section

open scoped BigOperators ComplexConjugate
open MeasureTheory

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- One integer Fourier mode on the coordinate torus of a finite phase packet. -/
abbrev FourierMode (P : FinitePhasePacket) :=
  Fin P.n → ℤ

/-- Frequency induced on the actual one-parameter orbit by one torus mode. -/
def FinitePhasePacket.modeFrequency
    (P : FinitePhasePacket) (m : FourierMode P) : ℝ :=
  ∑ i : Fin P.n, (m i : ℝ) * P.frequency i

/-- The genuine full-torus constant mode predicate. -/
def FourierMode.IsZero {P : FinitePhasePacket} (m : FourierMode P) : Prop :=
  ∀ i, m i = 0

/--
A finite Fourier polynomial on the coordinate torus, represented only by the
modes and coefficients actually used by one critical test.
-/
structure FiniteOrbitTest where
  packet : FinitePhasePacket
  termCount : ℕ
  mode : Fin termCount → FourierMode packet
  coefficient : Fin termCount → ℂ

/-- Full-torus average: retain exactly the genuine zero Fourier modes. -/
def FiniteOrbitTest.torusAverage (F : FiniteOrbitTest) : ℂ :=
  ∑ j : Fin F.termCount,
    if (F.mode j).IsZero then F.coefficient j else 0

/-- Finite-block character kernel along the actual one-parameter zero orbit. -/
def orbitCharacterAverage
    (P : FinitePhasePacket) (m : FourierMode P)
    (left right : ℝ) : ℂ :=
  ⨍ t in left..right,
    Complex.exp
      (Complex.I *
        (((P.modeFrequency m) * t : ℝ) : ℂ))

/-- Actual block average of one finite Fourier test. -/
def FiniteOrbitTest.blockAverage
    (F : FiniteOrbitTest) (left right : ℝ) : ℂ :=
  ∑ j : Fin F.termCount,
    F.coefficient j *
      orbitCharacterAverage F.packet (F.mode j) left right

/--
Complex orbit discrepancy from the independent/full-torus reference.

Nonzero exact relations and finite-time near-relations are treated by the same
character kernel; no separate relation and mixing fields are introduced.
-/
def FiniteOrbitTest.discrepancy
    (F : FiniteOrbitTest) (left right : ℝ) : ℂ :=
  F.blockAverage left right - F.torusAverage

/-- One directional real observable extracted from the complex discrepancy. -/
inductive DiscrepancyDirection
  | upperReal
  | lowerReal
  deriving DecidableEq, Repr

def directedRealDiscrepancy
    (direction : DiscrepancyDirection) (z : ℂ) : ℝ :=
  match direction with
  | .upperReal => z.re
  | .lowerReal => -z.re

/-- One critical finite-orbit functional request. -/
structure OrbitFunctionalRequest where
  test : FiniteOrbitTest
  left : ℝ
  right : ℝ
  scale : ℝ
  direction : DiscrepancyDirection
  left_lt_right : left < right
  scale_pos : 0 < scale

/-- Directional discrepancy actually consumed by the receiver. -/
def OrbitFunctionalRequest.loss (q : OrbitFunctionalRequest) : ℝ :=
  directedRealDiscrepancy q.direction
    (q.test.discrepancy q.left q.right)

/--
A family of canonical finite Fourier tests.  Regimes may use completely
different test polynomials while sharing the same orbit-discrepancy law.
-/
structure CriticalOrbitFunctionalFamily where
  requestCount : ℕ
  request : Fin requestCount → OrbitFunctionalRequest
  active : Fin requestCount → Prop
  complexity : Fin requestCount → ℕ
  regime : Fin requestCount → CriticalRegime

/--
Uniform critical orbit-functional zero loss.

This is the common finite-Fourier core underlying the optimized WA07 routes:
fixed-fourth wavelet tests on the upper side and finite phase-box localizers
on the positive-face side.
-/
def UniformCriticalOrbitFunctionalComparison
    (F : CriticalOrbitFunctionalFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ regime : CriticalRegime,
      ∃ N : ℕ, ∀ j : Fin F.requestCount,
        F.regime j = regime →
        F.active j →
        N ≤ F.complexity j →
        (F.request j).loss ≤ ε * (F.request j).scale

/--
The old pressure comparison and the new finite-orbit comparison are different
interfaces.  The latter is the optimized semantic core; no implication is
declared definitionally in either direction.
-/
structure WA07OptimizedInterfaces where
  orbitFunctional : Prop
  historicalGibbs : Prop

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
