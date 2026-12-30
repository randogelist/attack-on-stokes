import CollatzDeltaOne.Positive.Trimmed.main
import CollatzDeltaOne.Positive.Spine.EffectiveJoint
import CollatzDeltaOne.FixedNaturalDensity.main

/-!
A separate, smaller, fully specified lower bound. All parameters use only
elementary constants and finite operations. No numerical evaluation of the
powers is needed. The fixed r7 bound remains a different statement.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Effective
open Filter Topology FixedNaturalDensity
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def lossConstant : ℝ := rateScale * jointCost 4 + rateScale * geom 4 (99/100)

def startDepth : ℕ := 50000 + ⌈4 * lossConstant⌉₊

def floorValue : ℝ := floorAt startDepth

theorem uniform_loss :
    0 ≤ lossConstant ∧ ∀ t : ℕ, 50000 ≤ t → ∀ y : ℕ,
    value t y ≤ value (t+1) y + lossConstant / ((t:ℝ)+1)^2 := by
  obtain ⟨hA,herr⟩ := joint_bound 4
  obtain ⟨hB,hgeom⟩ := geom_bound 4 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact ⟨by unfold lossConstant rateScale; positivity, rate_of_constants herr hgeom⟩

private theorem depth_ok (K : ℝ) :
    50000 ≤ 50000 + ⌈4*K⌉₊ ∧ K / ((50000 + ⌈4*K⌉₊ : ℕ) : ℝ) ≤ 1/4 := by
  have hn : 50000 ≤ 50000 + ⌈4*K⌉₊ := Nat.le_add_right _ _
  refine ⟨hn, ?_⟩
  have hh : 4*K ≤ ((50000 + ⌈4*K⌉₊ : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh]

theorem main : 0 < floorValue ∧
    ∃ δ : ℝ, floorValue ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨hK,hs⟩ := uniform_loss
  have hd : 50000 ≤ startDepth ∧ lossConstant / (startDepth:ℝ) ≤ 1/4 :=
    depth_ok lossConstant
  have ht : 2 ≤ startDepth := le_trans (by decide : 2 ≤ (50000:ℕ)) hd.1
  exact ⟨floorAt_pos _, close_at ht hK hd.2 (fun t h => hs t (hd.1.trans h))⟩

/-- A fixed integer denominator. The trigonometric phase and the logarithmic
drift have both disappeared from this finite test. -/
def denominator : ℕ := 3 * 2^(2 * 3^(startDepth-1))

private theorem strict_test (p : ℕ) :
    1 / ((3 * 2^p : ℕ) : ℝ) < 1 / (16 * (2:ℝ)^p) / drift := by
  have hd : drift ≤ 1/6 := by
    unfold drift
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  push_cast
  have hp : (0:ℝ) < 2^p := by positivity
  have h := drift_pos
  rw [lt_div_iff₀ h, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hd hp.le,hp]

theorem ordinary_witnesses :
    ∀ᶠ X : ℕ in atTop, ∃ T : ℕ, X < denominator * (witnessed X T).card := by
  obtain ⟨_,δ,hl,_,ht⟩ := main
  have hp : 1 / (denominator : ℝ) < floorValue := strict_test (2 * 3^(startDepth-1))
  have hd : 0 < denominator := by unfold denominator; positivity
  have he : denominator - 1 + 1 = denominator := Nat.sub_add_cancel hd
  filter_upwards [eventually_ge_atTop (1:ℕ), ht.eventually (lt_mem_nhds (hp.trans_le hl))] with X hx hs
  have hw := share_iff_witnessed (denominator-1) X hx
  have hc := congrArg (fun n : ℕ => (n:ℝ)) he
  dsimp only at hc
  rw [Nat.cast_add, Nat.cast_one] at hc
  rw [hc,he] at hw
  exact hw.mp hs

theorem all_cutoffs :
    ∃ c : ℕ, 0 < c ∧ ∀ X : ℕ, 0 < X →
      ∃ T : ℕ, X < c * (witnessed X T).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ordinary_witnesses
  let c := denominator + N + 1
  refine ⟨c, by unfold c; omega, ?_⟩
  intro X hx
  by_cases hn : N ≤ X
  · obtain ⟨T,ht⟩ := hN X hn
    exact ⟨T, ht.trans_le (Nat.mul_le_mul_right _ (by unfold c; omega : denominator ≤ c))⟩
  · have hm : 1 ∈ witnessed X 0 :=
      (mem_witnessed X 0 1).mpr
        ⟨Finset.mem_Icc.mpr ⟨le_rfl,hx⟩,0, Finset.mem_range.mpr (by decide), rfl⟩
    have hc : 1 ≤ (witnessed X 0).card := Finset.card_pos.mpr ⟨1,hm⟩
    refine ⟨0, (show X < c by unfold c; omega).trans_le ?_⟩
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left c hc

#print axioms joint_bound
#print axioms main
#print axioms ordinary_witnesses
#print axioms all_cutoffs

end CollatzDeltaOne.Positive.Effective
end
