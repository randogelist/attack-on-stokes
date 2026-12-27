import HLChan.Signed599.Spine.Inputs

/-! Restore the anchor restriction after bounding the discarded modes.
Use only signed differences and the stated absolute error estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Filter
open scoped Classical

namespace MasterPackage.HardyLittlewood.Signed599

private theorem abs_three {x a b c t : ℝ} (he : x = a - b + c)
    (ha : |a| ≤ t) (hb : |b| ≤ t) (hc : |c| ≤ t) : |x| ≤ 3 * t := by
  rw [he]
  refine (abs_add_le _ _).trans ?_
  have h := abs_sub a b
  linarith only [h, ha, hb, hc]

theorem Pruning.small (p : Pruning) (i : ℕ) (hi : 0 < i) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, |(V565 i N : ℝ) - (V599 i N : ℝ)| ≤
      δ * (lengthX i N : ℝ) ^ nu i := by
  have ht : 0 < δ / 3 := by positivity
  filter_upwards [cost_small p.cancellation i hi _ ht,
    cost_small (p.anchors false) i hi _ ht, cost_small (p.anchors true) i hi _ ht]
    with N hc ha hb
  have he : (V565 i N : ℝ) - (V599 i N : ℝ) =
      (removed i N : ℝ) - (boundary false i N : ℝ) + (boundary true i N : ℝ) := by
    simpa only [Rat.cast_sub, Rat.cast_add] using
      congrArg (fun q : ℚ => (q : ℝ)) (restore_anchors i N)
  exact (abs_three he hc ha hb).trans_eq (by ring)

theorem Pruning.sample (p : Pruning) {i : ℕ} (hi : 0 < i) (hs : Success i) :
    EventuallyHits i fun N => (V565 i N : ℝ) ≤ 2 * (lengthX i N : ℝ) ^ nu i := by
  apply hits_mono ((success_iff i).mp hs)
  filter_upwards [p.small i hi 1 zero_lt_one] with N he
  intro h
  linarith only [h, (le_abs_self _).trans he]

theorem Pruning.eventually_pass (p : Pruning) (hv : Cost V565) {i : ℕ}
    (hi : 0 < i) : ∀ᶠ N : ℕ in atTop, Pass i (lengthX i N) (V599 i N) := by
  filter_upwards [cost_small hv i hi (1/2) (by norm_num),
    p.small i hi (1/2) (by norm_num)] with N h₁ h₂
  apply (pass_iff i _ _).mpr
  have ha := (le_abs_self _).trans h₁
  have hb := (neg_le_abs _).trans h₂
  linarith only [ha, hb]

end MasterPackage.HardyLittlewood.Signed599
end
