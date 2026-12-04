import Spine.Bridges.CriticalDuhamel
import Spine.Bridges.StokesRestriction

/-! # Horizon compatibility of the periodic critical response

The graph chart uses the actual initial field and normalized Stokes forcing.
Its inverse estimates depend on viscosity and the radius of the graph ball.
-/

namespace StrongMeasureman.TorusHorizonResponse

open MeasureTheory Set AttackOnStokes.Bridges
open FourierTrace StokesSpectrum GraphData
open scoped ENNReal Interval

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 80000

abbrev model := CriticalDuhamel.Periodic.model 1 true
abbrev Window (T : ℝ) := Data model T

abbrev context {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) :=
  CriticalDuhamel.Periodic.aggregateContext 1 true hT hν (ContinuousLinearEquiv.refl ℝ (Window T))

/-- The constant is independent of the window length. -/
def bound (ν R : ℝ) : ℝ :=
  NormalizedResponse.gain (NormalizedResponse.kappa ν (CriticalDuhamel.Periodic.productConstant 1 true)
    (CriticalDuhamel.Periodic.constant true ν)) R

theorem inverse_laws {T ν : ℝ} (hT : 0 < T) (hν : 0 < ν) (u v : Window T) :
    (context hT hν).linear u ((context hT hν).inverse u v) = v ∧
    (context hT hν).inverse u ((context hT hν).linear u v) = v :=
  (CriticalDuhamel.Periodic.aggregate 1 true hT hν (ContinuousLinearEquiv.refl ℝ (Window T))).2.1.1 u v

theorem uniform_inverse_bound {ν R : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) {T : ℝ} (hT : 0 < T)
    (u : Window T) (hu : ‖u‖ ≤ R) : ‖(context hT hν).inverse u‖ ≤ bound ν R :=
  (CriticalDuhamel.Periodic.aggregate 1 true hT hν (ContinuousLinearEquiv.refl ℝ (Window T))).2.1.2 R hR u hu

/-- Restrictions preserve the initial trace and take the actual L² force class
on the shorter window. -/
def restrictWindow {S T : ℝ} (hst : S ≤ T) (x : Window T) : Window S :=
  WithLp.toLp 2 (x.fst, CriticalLocal.restrictTime hst x.snd)

private theorem inverse_of_commutes {X Y : Type*} (cut : X → Y) (L R : X → X) (M N : Y → Y)
    (commutes : ∀ x, cut (L x) = M (cut x)) (right : ∀ x, L (R x) = x)
    (left : ∀ y, N (M y) = y) (e : X) : cut (R e) = N (cut e) :=
  (left _).symm.trans (congrArg N ((commutes (R e)).symm.trans (congrArg cut (right e))))

/-- Naturality of the native linearized responses follows from naturality of
the differential and its two finite-window inverse equations. -/
theorem restrict_inverse_of_linear {S T ν : ℝ} (hS : 0 < S) (hst : S ≤ T) (hν : 0 < ν)
    (u : Window T) (commutes : ∀ v, restrictWindow hst ((context (hS.trans_le hst) hν).linear u v) =
      (context hS hν).linear (restrictWindow hst u) (restrictWindow hst v)) (e : Window T) :
    restrictWindow hst ((context (hS.trans_le hst) hν).inverse u e) =
      (context hS hν).inverse (restrictWindow hst u) (restrictWindow hst e) :=
  inverse_of_commutes (restrictWindow hst) ((context (hS.trans_le hst) hν).linear u)
    ((context (hS.trans_le hst) hν).inverse u) ((context hS hν).linear (restrictWindow hst u))
    ((context hS hν).inverse (restrictWindow hst u)) commutes
    (fun x => (inverse_laws (hS.trans_le hst) hν u x).1)
    (fun y => (inverse_laws hS hν (restrictWindow hst u) y).2) e

#print axioms inverse_laws
#print axioms uniform_inverse_bound
#print axioms restrict_inverse_of_linear

end
end StrongMeasureman.TorusHorizonResponse
