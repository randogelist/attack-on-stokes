import KTheta6N.Spine.RateMeshClose

/-!
# Exact half-interval integrals of the actual threshold events (candidate)

The actual signed-class events are strict or weak steps according to the
fractional coordinate. Their integral is independent of that endpoint convention.
This candidate does not establish the finite profile partition, certificate
attachment, global prime limit, or middle-prime rate. No local Lean run.
-/

open MeasureTheory Set intervalIntegral
namespace KTheta.RateEventIntegral
noncomputable section

/-- Threshold of the actual binary event. -/
def eventCut (x : ℝ) : ℝ :=
  if ActualDeficit.fracCoord x ≤ 1/2 then ActualDeficit.fracCoord x
  else 1 - ActualDeficit.fracCoord x

/-- Both possible threshold branches lie in the half-interval. -/
theorem eventCut_mem (x : ℝ) : eventCut x ∈ Set.Icc 0 (1/2 : ℝ) := by
  have h0 := ActualDeficit.fracCoord_nonneg x
  have h1 := ActualDeficit.fracCoord_lt_one x
  unfold eventCut
  split_ifs with h <;> constructor <;> linarith

/-- The binary event vanishes strictly below its cut. -/
theorem event_below (x u : ℝ) (hu : u < eventCut x) :
    ActualDeficit.realCountEvent x u = 0 := by
  by_cases h : ActualDeficit.fracCoord x ≤ 1/2
  · unfold eventCut at hu
    rw [if_pos h] at hu
    unfold ActualDeficit.realCountEvent
    rw [if_pos h]
    unfold RateScaledMesh.step
    rw [if_neg (not_lt_of_ge hu.le)]
  · unfold eventCut at hu
    rw [if_neg h] at hu
    unfold ActualDeficit.realCountEvent
    rw [if_neg h]
    unfold RateScaledMesh.stepClosed
    rw [if_neg (not_le_of_gt hu)]

/-- The binary event is one strictly above its cut. -/
theorem event_above (x u : ℝ) (hu : eventCut x < u) :
    ActualDeficit.realCountEvent x u = 1 := by
  by_cases h : ActualDeficit.fracCoord x ≤ 1/2
  · unfold eventCut at hu
    rw [if_pos h] at hu
    unfold ActualDeficit.realCountEvent
    rw [if_pos h]
    unfold RateScaledMesh.step
    rw [if_pos hu]
  · unfold eventCut at hu
    rw [if_neg h] at hu
    unfold ActualDeficit.realCountEvent
    rw [if_neg h]
    unfold RateScaledMesh.stepClosed
    rw [if_pos hu.le]

/-- A monotone unit step integrates to the length of its upper interval,
regardless of its value exactly at the cut. -/
theorem monotone_cut_integral (f : ℝ → ℝ) (c : ℝ)
    (hc : c ∈ Set.Icc 0 (1/2 : ℝ)) (hf : Monotone f)
    (hbelow : ∀ u ∈ Set.Ioo (0 : ℝ) c, f u = 0)
    (habove : ∀ u ∈ Set.Ioo c (1/2 : ℝ), f u = 1) :
    (∫ u in (0 : ℝ)..(1/2 : ℝ), f u) = 1/2-c := by
  have hleft : (∫ u in (0 : ℝ)..c, f u) = 0 := by
    calc
      (∫ u in (0 : ℝ)..c, f u) = ∫ _u in (0 : ℝ)..c, (0 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hc.1
        exact hbelow
      _ = 0 := by simp
  have hright : (∫ u in c..(1/2 : ℝ), f u) = 1/2-c := by
    calc
      (∫ u in c..(1/2 : ℝ), f u) = ∫ _u in c..(1/2 : ℝ), (1 : ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hc.2
        exact habove
      _ = 1/2-c := by simp
  have hi1 : IntervalIntegrable f volume (0 : ℝ) c := hf.intervalIntegrable
  have hi2 : IntervalIntegrable f volume c (1/2 : ℝ) := hf.intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  linarith

/-- Exact half-interval integral of one actual event. -/
theorem event_integral (x : ℝ) :
    (∫ u in (0 : ℝ)..(1/2 : ℝ), ActualDeficit.realCountEvent x u) =
      1/2-eventCut x := by
  apply monotone_cut_integral _ (eventCut x) (eventCut_mem x)
    (ActualDeficit.real_count_event_monotone x)
  · intro u hu
    exact event_below x u hu.2
  · intro u hu
    exact event_above x u hu.1

/-- The product of two actual events has the maximum of their cuts, including
when their strict and weak threshold conventions differ. -/
theorem product_integral (x y : ℝ) :
    (∫ u in (0 : ℝ)..(1/2 : ℝ),
      ActualDeficit.realCountEvent x u * ActualDeficit.realCountEvent y u) =
      1/2-max (eventCut x) (eventCut y) := by
  have hx := eventCut_mem x
  have hy := eventCut_mem y
  have hc : max (eventCut x) (eventCut y) ∈ Set.Icc 0 (1/2 : ℝ) :=
    ⟨le_max_of_le_left hx.1, max_le hx.2 hy.2⟩
  apply monotone_cut_integral _ _ hc
    (ActualDeficit.real_count_event_product_monotone x y)
  · intro u hu
    rcases (lt_max_iff.mp hu.2) with h | h
    · rw [event_below x u h, zero_mul]
    · rw [event_below y u h, mul_zero]
  · intro u hu
    have hh := max_lt_iff.mp hu.1
    rw [event_above x u hh.1, event_above y u hh.2, one_mul]

/-- Exact analytic formula for the actual deficit integral. It remains valid
when the two cuts coincide because the interaction uses their maximum. -/
theorem deficitIntegral_exact (x : ℝ) :
    let z := ActualDeficit.baseOffset x
    let a := -5*ActualDeficit.countDirection x
    let b := ActualDeficit.countDirection (8*x)
    let F : ℤ → ℝ := fun d => (NextProof.Rate.progressionDeficit d : ℝ)
    NextProof.Rate.deficitIntegral x =
      F z / 2 +
      (F (z+a)-F z)*(1/2-eventCut x) +
      (F (z+b)-F z)*(1/2-eventCut (8*x)) +
      (F (z+a+b)-F (z+a)-F (z+b)+F z)*
        (1/2-max (eventCut x) (eventCut (8*x))) := by
  dsimp only
  unfold NextProof.Rate.deficitIntegral
  rw [RateMeshClose.deficit_half_integral_eq_model]
  change (∫ u in (0:ℝ)..(1/2:ℝ),
    (NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x) : ℝ) +
      ((NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x +
          -5*ActualDeficit.countDirection x) : ℝ) -
        (NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x) : ℝ)) *
          ActualDeficit.realCountEvent x u +
      ((NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x +
          ActualDeficit.countDirection (8*x)) : ℝ) -
        (NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x) : ℝ)) *
          ActualDeficit.realCountEvent (8*x) u +
      ((NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x +
          -5*ActualDeficit.countDirection x + ActualDeficit.countDirection (8*x)) : ℝ) -
        (NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x +
          -5*ActualDeficit.countDirection x) : ℝ) -
        (NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x +
          ActualDeficit.countDirection (8*x)) : ℝ) +
        (NextProof.Rate.progressionDeficit (ActualDeficit.baseOffset x) : ℝ)) *
          (ActualDeficit.realCountEvent x u * ActualDeficit.realCountEvent (8*x) u)) = _
  have hx : IntervalIntegrable (ActualDeficit.realCountEvent x) volume 0 (1/2 : ℝ) :=
    (ActualDeficit.real_count_event_monotone x).intervalIntegrable
  have hy : IntervalIntegrable (ActualDeficit.realCountEvent (8*x)) volume 0 (1/2 : ℝ) :=
    (ActualDeficit.real_count_event_monotone (8*x)).intervalIntegrable
  have hxy : IntervalIntegrable (fun u => ActualDeficit.realCountEvent x u *
      ActualDeficit.realCountEvent (8*x) u) volume 0 (1/2 : ℝ) :=
    (ActualDeficit.real_count_event_product_monotone x (8*x)).intervalIntegrable
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_const.add (hx.const_mul _)).add (hy.const_mul _)) (hxy.const_mul _),
    intervalIntegral.integral_add (intervalIntegrable_const.add (hx.const_mul _)) (hy.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (hx.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, event_integral, event_integral, product_integral]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

end
end KTheta.RateEventIntegral
