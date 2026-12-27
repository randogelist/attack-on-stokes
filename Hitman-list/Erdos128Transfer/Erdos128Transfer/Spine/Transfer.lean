import Erdos128Transfer.Spine.Bisection

/-! Equations (22), (24), (31), (32).
A half uses absolute mass 1/2. All data are functions on the same sites.
The excluded, fixed and residual masses may represent split copies. -/
noncomputable section
namespace Erdos128Transfer
variable {ι : Type*} [Fintype ι]

def Half (w x : ι → ℝ) : Prop := 0 ≤ x ∧ x ≤ w ∧ mass x = 1/2

namespace Graph
variable (G : Graph ι)

def Move (w x u v : ι → ℝ) : Prop :=
  0 ≤ u ∧ u ≤ x ∧ 0 ≤ v ∧ v ≤ w-x ∧ mass u = mass v ∧ ∀ i, u i * v i = 0

def Strict24 (w x : ι → ℝ) : Prop :=
  ∃ u v, Move w x u v ∧ G.cost u + G.cost v + G.pair x (v-u) < G.pair u v

theorem balance22 (x u v : ι → ℝ) :
    G.cost (x-u+v) =
      G.cost x + G.cost u + G.cost v + G.pair x (v-u) - G.pair u v := by
  rw [cost_add, cost_sub, pair_sub_left, pair_sub_right]
  ring

theorem move_half {w x u v : ι → ℝ} (hx : Half w x) (h : Move w x u v) :
    Half w (x-u+v) := by
  obtain ⟨hu, hux, hv, hvw, he, _⟩ := h
  refine ⟨add_nonneg (sub_nonneg.mpr hux) hv, ?_, ?_⟩
  · have hh := add_le_add (sub_le_self x hu) hvw
    exact hh.trans_eq (by abel)
  · rw [mass_add, mass_sub, he, hx.2.2]
    ring

theorem descent24 {w x y : ι → ℝ} (hx : Half w x) (hy : Half w y)
    (hc : G.cost y < G.cost x) : G.Strict24 w x := by
  let c : ι → ℝ := fun i => min (x i) (y i)
  have hc0 : 0 ≤ c := fun i => le_min (hx.1 i) (hy.1 i)
  have hcx : c ≤ x := fun i => min_le_left _ _
  have hcy : c ≤ y := fun i => min_le_right _ _
  have hmove : Move w x (x-c) (y-c) := by
    refine ⟨sub_nonneg.mpr hcx, sub_le_self _ hc0, sub_nonneg.mpr hcy, ?_, ?_, ?_⟩
    · intro i
      change y i - min (x i) (y i) ≤ w i - x i
      rcases le_total (x i) (y i) with h | h
      · rw [min_eq_left h]
        exact sub_le_sub (hy.2.1 i) le_rfl
      · rw [min_eq_right h, sub_self]
        exact sub_nonneg.mpr (hx.2.1 i)
    · rw [mass_sub, mass_sub, hx.2.2, hy.2.2]
    · intro i
      change (x i - min (x i) (y i)) * (y i - min (x i) (y i)) = 0
      rcases le_total (x i) (y i) with h | h
      · rw [min_eq_left h, sub_self, zero_mul]
      · rw [min_eq_right h, sub_self, mul_zero]
  refine ⟨x-c, y-c, hmove, ?_⟩
  have hh := G.balance22 x (x-c) (y-c)
  rw [show x - (x-c) + (y-c) = y by abel] at hh
  linarith

theorem strict24_iff {w x : ι → ℝ} (hx : Half w x) :
    G.Strict24 w x ↔ ∃ y, Half w y ∧ G.cost y < G.cost x := by
  constructor
  · rintro ⟨u, v, h, hlt⟩
    refine ⟨x-u+v, move_half hx h, ?_⟩
    rw [balance22]
    linarith
  · rintro ⟨y, hy, hlt⟩
    exact G.descent24 hx hy hlt

/-- Two nonimproving moves may improve jointly through this mixed term. -/
theorem mixed (x z₁ z₂ : ι → ℝ) :
    G.cost x - G.cost (x + (z₁+z₂)) =
      (G.cost x - G.cost (x+z₁)) + (G.cost x - G.cost (x+z₂)) -
      G.pair z₁ z₂ := by
  simp only [cost_add, pair_add_right]
  ring

/-- Fixed capacities a, excluded capacities b, and remainder r. -/
structure Blocks (w a b r : ι → ℝ) : Prop where
  fixed : 0 ≤ a
  excluded : 0 ≤ b
  residual : 0 ≤ r
  total : a + b + r = w
  balanced : mass a = mass b
  independent : G.cost a = 0

theorem extend_half {w a b r z : ι → ℝ} (hw : mass w = 1)
    (hd : G.Blocks w a b r) (hz : 0 ≤ z) (hupper : z ≤ r) (hm : mass z = mass r/2) :
    Half w (a+z) := by
  refine ⟨add_nonneg hd.fixed hz, ?_, ?_⟩
  · exact (add_le_add (show a ≤ a+b from le_add_of_nonneg_right hd.excluded) hupper).trans_eq hd.total
  · have ht := congrArg mass hd.total
    rw [mass_add, mass_add, hw, ← hd.balanced] at ht
    rw [mass_add, hm]
    linarith

theorem block_pair {w a b r : ι → ℝ} (hw : mass w = 1)
    (hd : G.Blocks w a b r) :
    ∃ y y', Half w y ∧ Half w y' ∧
      G.cost y + G.cost y' ≤ G.pair a r + (mass r)^2 / 16 := by
  obtain ⟨z, hz, hzr, hm, hc⟩ := G.bisection hd.residual
  have hm' : mass (r-z) = mass r / 2 := by rw [mass_sub, hm]; ring
  refine ⟨a+z, a+(r-z), G.extend_half hw hd hz hzr hm,
    G.extend_half hw hd (sub_nonneg.mpr hzr) (sub_le_self _ hz) hm', ?_⟩
  rw [cost_add, cost_add, hd.independent, pair_sub_right]
  linarith

theorem block_transfer {w x a b r : ι → ℝ} (hw : mass w = 1) (hx : Half w x)
    (hd : G.Blocks w a b r) (hlt : G.pair a r + (mass r)^2 / 16 < 2 * G.cost x) :
    G.Strict24 w x := by
  obtain ⟨y, z, hy, hz, hc⟩ := G.block_pair hw hd
  by_cases hh : G.cost y < G.cost x
  · exact G.descent24 hx hy hh
  · exact G.descent24 hx hz (by linarith)

theorem necessary32 {w x a b r : ι → ℝ} (hw : mass w = 1) (hx : Half w x)
    (hd : G.Blocks w a b r) (hno : ¬ G.Strict24 w x) :
    G.pair a b ≤ G.pair a w - 2*G.cost x + (1/2 - mass a)^2 / 4 := by
  have ht := congrArg mass hd.total
  rw [mass_add, mass_add, hw, ← hd.balanced] at ht
  have hr : mass r = 1 - 2*mass a := by linarith
  have hc : 2*G.cost x ≤ G.pair a r + (mass r)^2 / 16 :=
    le_of_not_gt fun h => hno (G.block_transfer hw hx hd h)
  have hh := congrArg (G.pair a) hd.total
  rw [pair_add_right, pair_add_right] at hh
  have hi := hd.independent
  unfold cost at hi
  rw [hr] at hc
  nlinarith only [hc, hh, hi]

end Graph
end Erdos128Transfer
