import SelfContainedZeta7.StrongConditionalClosure
import Zeta7Spine.SeriesIsolation.Closure_uncompiled
import Zeta7Spine.SeriesIsolation.Identification_uncompiled

/-!
Original interface receiving theorem: transport exactly the existing four
research inputs to the parallel series receiver, then rewrite its conclusion
using the proved standard-value identity. No additional research premise.
Prepared source, not a verified compatibility theorem.
-/
set_option autoImplicit false
noncomputable section

namespace Zeta7Spine.SeriesIsolation.StandardAdapter

open Zeta7Spine.SeriesIsolation

theorem strongConditionalClosureViaSeries
    (F : SelfContainedZeta7.Zeta7MomentFamily)
    (kummerInput : SelfContainedZeta7.RE01_WeightedKummerSmith)
    (aggregate : SelfContainedZeta7.RE03_AggregateProvider F kummerInput)
    (analytic : SelfContainedZeta7.RE04_ActualAnalyticEnergy F aggregate.data) :
    Irrational (riemannZeta (7 : ℂ)).re := by
  let G : Closure.Zeta7MomentFamily :=
    ⟨F.dimension, F.numerator, F.poles, F.dimension_bound⟩
  let K : Closure.RE01_WeightedKummerSmith :=
    ⟨kummerInput.finite_difference_divisibility⟩
  let S : Closure.RE02_FullPencilSmithTransfer G K :=
    ⟨aggregate.smith.localSmithBound, aggregate.smith.actual_full_pencil_cost⟩
  let D : Closure.RE03Data G := {
    Lsmall := aggregate.data.Lsmall
    Llarge := aggregate.data.Llarge
    q := aggregate.data.q
    eta := aggregate.data.eta
    a := aggregate.data.a
    e := aggregate.data.e
    w := aggregate.data.w
    denominator_split := aggregate.data.denominator_split
    nonnegative_w := aggregate.data.nonnegative_w
    strict_threshold := aggregate.data.strict_threshold
    multiplier_bound := aggregate.data.multiplier_bound
    vanishing_error := aggregate.data.vanishing_error
    exact_readout := aggregate.data.exact_readout
    cofinal_recovery := aggregate.data.cofinal_recovery }
  let A : Closure.RE03_AggregateProvider G K := ⟨S, D⟩
  have H : Closure.RE04_ActualAnalyticEnergy G A.data := by
    constructor
    · simpa only [Identification.riemannZeta_seven_re_eq] using analytic.raw_positive
    · simpa only [Identification.riemannZeta_seven_re_eq] using analytic.arbitrary_slack
  rw [Identification.riemannZeta_seven_re_eq]
  exact Closure.strongConditionalClosure G K A H

end Zeta7Spine.SeriesIsolation.StandardAdapter
