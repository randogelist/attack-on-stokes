import MontgomeryTheoremPackage.Spine.Core
import Mathlib.MeasureTheory.Integral.IntervalAverage

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MeasureTheory

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- A real harmonic coefficient written in cosine/sine coordinates. -/
structure HarmonicCoefficient where
  cosine : ℝ
  sine : ℝ

/-- Euclidean amplitude of one harmonic coefficient. -/
def HarmonicCoefficient.radius (c : HarmonicCoefficient) : ℝ :=
  Real.sqrt (c.cosine ^ 2 + c.sine ^ 2)

/-- A finite real trigonometric packet. -/
structure FinitePhasePacket where
  n : ℕ
  frequency : Fin n → ℝ
  coefficient : Fin n → HarmonicCoefficient

/-- Value of a finite phase packet along the actual one-parameter orbit. -/
def FinitePhasePacket.signal (P : FinitePhasePacket) (t : ℝ) : ℝ :=
  ∑ i : Fin P.n,
    (P.coefficient i).cosine * Real.cos (P.frequency i * t) +
      (P.coefficient i).sine * Real.sin (P.frequency i * t)

/--
The normalized modified-Bessel I0 integral, in its symmetric cosh form:
  I0(z) = average_{theta in [-pi,pi]} cosh(z cos theta).
By half-period symmetry this equals the usual average of exp(z cos theta).
The symmetric representation makes positivity and the subgaussian upper bound
definitionally convenient.
-/
def modifiedBesselI0 (z : ℝ) : ℝ :=
  ⨍ θ in (-Real.pi)..Real.pi, Real.cosh (z * Real.cos θ)

/-- One finite Gibbs-pressure request. -/
structure GibbsRequest where
  packet : FinitePhasePacket
  left : ℝ
  right : ℝ
  tilt : ℝ
  scale : ℝ
  left_lt_right : left < right
  tilt_nonneg : 0 ≤ tilt
  scale_pos : 0 < scale

/-- Exponential moment on the actual one-parameter orbit. -/
def GibbsRequest.blockMoment (q : GibbsRequest) : ℝ :=
  ⨍ t in q.left..q.right, Real.exp (q.tilt * q.packet.signal t)

/-- Logarithmic pressure of the actual block orbit. -/
def GibbsRequest.blockPressure (q : GibbsRequest) : ℝ :=
  Real.log q.blockMoment

/--
Independent/full-torus pressure.  For a product torus this is the logarithm
of the product of the I0 factors, hence the finite sum below.
-/
def GibbsRequest.torusPressure (q : GibbsRequest) : ℝ :=
  ∑ i : Fin q.packet.n,
    Real.log
      (modifiedBesselI0
        (q.tilt * (q.packet.coefficient i).radius))

/-- Absolute pressure discrepancy for one request. -/
def GibbsRequest.pressureError (q : GibbsRequest) : ℝ :=
  |q.blockPressure - q.torusPressure|

/--
The two packet regimes needed by the strongest ordinary Montgomery route.
The upper-shell constructor includes the sign because both signed shell
pressures must be controlled; the lower side needs only the positive face,
since the opposite face is obtained by cubic sign transfer.
-/
/--
Critical regimes.  The positive-face regime carries an integer slack parameter
r, interpreted by the canonical family as time exponent 1 + 1/(r+1).
Thresholds in WA07 are allowed to depend on this fixed slack.
-/
inductive CriticalRegime
  | upper
  | positiveFace (slack : ℕ)
  deriving DecidableEq, Repr

inductive CriticalIndex
  | upperShell (Y shell : ℕ) (negative : Bool)
  | positiveFace (slack H : ℕ)
  deriving DecidableEq, Repr

def CriticalIndex.regime : CriticalIndex → CriticalRegime
  | .upperShell _ _ _ => .upper
  | .positiveFace slack _ => .positiveFace slack

/--
A concrete family of canonical critical Gibbs requests.  The family carries
only packet/request data and an activity predicate; it carries no Montgomery
conclusion and no WA04/WA05 output field.
-/
structure MontgomeryCriticalFamily where
  request : CriticalIndex → GibbsRequest
  active : CriticalIndex → Prop
  complexity : CriticalIndex → ℕ

/--
Directional pressure loss. The upper-shell regime needs only
P_block <= P_torus + o(scale), while the positive-face regime needs only
P_block >= P_torus - o(scale).
-/
def MontgomeryCriticalFamily.directionalPressureLoss
    (F : MontgomeryCriticalFamily) (i : CriticalIndex) : ℝ :=
  match i with
  | .upperShell Y shell negative =>
      let q := F.request (.upperShell Y shell negative)
      q.blockPressure - q.torusPressure
  | .positiveFace slack H =>
      let q := F.request (.positiveFace slack H)
      q.torusPressure - q.blockPressure

/--
Uniform directional zero-loss orbit/torus pressure comparison on the canonical
critical request family. This is the singular WA07 law.
-/
def UniformGibbsOrbitComparison (F : MontgomeryCriticalFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ regime : CriticalRegime,
      ∃ N : ℕ, ∀ i : CriticalIndex,
        i.regime = regime →
        F.active i →
        N ≤ F.complexity i →
        F.directionalPressureLoss i ≤ ε * (F.request i).scale

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
