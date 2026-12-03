import Spine.M01.CriticalStokes
import Spine.M02.CriticalAdmission
import Mathlib.Topology.MetricSpace.Contracting

/-! Actual Banach fixed-point recovery from the strict critical gauge.
The inverse and bounded bilinear response are supplied by native calibration,
not assumed to exist for every datum. -/
namespace AttackOnStokes
open Set Metric Function
open scoped NNReal
noncomputable section

variable {X : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem criticalResponse_fixedPoint (Q : X →L[ℝ] (X →L[ℝ] X))
    (b : X) (β : ℝ)
    (hQ : ∀ x z, ‖Q x z‖ ≤ β * ‖x‖ * ‖z‖)
    (ha : StrictCriticalAdmission β ‖b‖) :
    ∃ h : X, ‖h‖ ≤ 2 * ‖b‖ ∧ h = b + Q h h := by
  let q : ℝ := ‖b‖
  let s : Set X := closedBall 0 (2 * q)
  let f : X → X := fun x => b + Q x x
  have hβ : 0 ≤ β := ha.1
  have hq : 0 ≤ q := norm_nonneg b
  let k : ℝ≥0 := ⟨4 * β * q, by positivity⟩
  have hk : k < 1 := by
    change 4 * β * q < (1 : ℝ)
    exact ha.2.2
  have hmaps : MapsTo f s s := by
    intro x hx
    have hx' : ‖x‖ ≤ 2 * q := by
      simpa only [s, mem_closedBall, dist_zero_right] using hx
    change dist (f x) 0 ≤ 2 * q
    rw [dist_zero_right]
    change ‖b + Q x x‖ ≤ 2 * q
    calc
      ‖b + Q x x‖ ≤ ‖b‖ + ‖Q x x‖ := norm_add_le _ _
      _ ≤ q + β * ‖x‖ * ‖x‖ := add_le_add (le_refl ‖b‖) (hQ x x)
      _ ≤ q + β * (2 * q) ^ 2 := by
        have hprod : ‖x‖ * ‖x‖ ≤ (2 * q) * (2 * q) :=
          mul_le_mul hx' hx' (norm_nonneg _) (by positivity)
        calc
          q + β * ‖x‖ * ‖x‖ = q + β * (‖x‖ * ‖x‖) := by ring
          _ ≤ q + β * ((2 * q) * (2 * q)) :=
            add_le_add (le_refl q) (mul_le_mul_of_nonneg_left hprod hβ)
          _ = q + β * (2 * q) ^ 2 := by ring
      _ ≤ 2 * q := criticalAdmission_ballMajorant β q ha
  have hLip : LipschitzWith k (hmaps.restrict f s s) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x z
    let x' : X := x.1
    let z' : X := z.1
    have hx : ‖x'‖ ≤ 2 * q := by
      simpa only [x', s, mem_closedBall, dist_zero_right] using x.2
    have hz : ‖z'‖ ≤ 2 * q := by
      simpa only [z', s, mem_closedBall, dist_zero_right] using z.2
    change dist (f x') (f z') ≤ (4 * β * q) * dist x' z'
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : f x' - f z' =
        Q (x' - z') x' + Q z' (x' - z') := by
      simp only [f, map_sub, ContinuousLinearMap.sub_apply] <;> abel
    rw [hdiff]
    calc
      ‖Q (x' - z') x' + Q z' (x' - z')‖ ≤
          ‖Q (x' - z') x'‖ + ‖Q z' (x' - z')‖ := norm_add_le _ _
      _ ≤ β * ‖x' - z'‖ * ‖x'‖ + β * ‖z'‖ * ‖x' - z'‖ :=
        add_le_add (hQ _ _) (hQ _ _)
      _ = β * (‖x'‖ + ‖z'‖) * ‖x' - z'‖ := by ring
      _ ≤ (4 * β * q) * ‖x' - z'‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        calc
          β * (‖x'‖ + ‖z'‖) ≤ β * (2 * q + 2 * q) :=
            mul_le_mul_of_nonneg_left (add_le_add hx hz) hβ
          _ = 4 * β * q := by ring
  have hcontract : ContractingWith k (hmaps.restrict f s s) := ⟨hk, hLip⟩
  have hcomplete : IsComplete s := isClosed_closedBall.isComplete
  have hstart : (0 : X) ∈ s := mem_closedBall_self (by positivity)
  obtain ⟨h, hh, hfix, _, _⟩ :=
    ContractingWith.exists_fixedPoint' hcomplete hmaps hcontract hstart (edist_ne_top _ _)
  refine ⟨h, ?_, ?_⟩
  · simpa only [s, mem_closedBall, dist_zero_right, q] using hh
  · exact hfix.eq.symm

/-- The reference-centered inverse solves the exact critical graph
equation. Both the actual inverse law and bilinear calibration are explicit. -/
def CriticalResponseWitness (Q : X →L[ℝ] (X →L[ℝ] X)) (y : X) : Prop :=
  ∃ (v : X) (R : X →L[ℝ] X) (P : X →L[ℝ] (X →L[ℝ] X)) (β : ℝ),
    (∀ e, R e - (Q v (R e) + Q (R e) v) = e) ∧
    (∀ x z, P x z = R (Q x z)) ∧
    (∀ x z, ‖P x z‖ ≤ β * ‖x‖ * ‖z‖) ∧
    StrictCriticalAdmission β ‖R (y - criticalDuhamelGraph Q v)‖

theorem criticalResponse_targetHit (Q : X →L[ℝ] (X →L[ℝ] X)) (y : X)
    (hw : CriticalResponseWitness Q y) :
    ∃ u : X, criticalDuhamelGraph Q u = y := by
  obtain ⟨v, R, P, β, hinv, hP, hbound, hadm⟩ := hw
  let e := y - criticalDuhamelGraph Q v
  obtain ⟨h, _, hfix⟩ := criticalResponse_fixedPoint P (R e) β hbound hadm
  have hresponse : h = R (e + Q h h) := by
    calc
      h = R e + P h h := hfix
      _ = R e + R (Q h h) := by rw [hP]
      _ = R (e + Q h h) := (map_add R _ _).symm
  have hl : h - (Q v h + Q h v) = e + Q h h := by
    calc
      h - (Q v h + Q h v) =
          R (e + Q h h) - (Q v (R (e + Q h h)) + Q (R (e + Q h h)) v) :=
        congrArg (fun z => z - (Q v z + Q z v)) hresponse
      _ = e + Q h h := hinv _
  refine ⟨v + h, ?_⟩
  rw [criticalDuhamelGraph_add, hl]
  dsimp [e]
  abel

end
end AttackOnStokes
