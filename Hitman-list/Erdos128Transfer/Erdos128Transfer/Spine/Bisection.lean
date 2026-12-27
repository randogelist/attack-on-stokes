import Erdos128Transfer.Spine.Moment

/-! BX26.13. The capacities are real. No minimum counterexample or
numerical tolerance occurs in the complementary-half bound. -/
noncomputable section
open Finset
namespace Erdos128Transfer.Graph
variable {ι : Type*} [Fintype ι] (G : Graph ι)

def Split (v z : ι → ℝ) : Prop :=
  0 ≤ z ∧ z ≤ v ∧ mass z = mass v / 2 ∧
  G.cost z + G.cost (v-z) ≤ (mass v)^2 / 16

private theorem scale_box {b : ι → ℝ} (hb : 0 ≤ b) {t : ℝ} (hp : 0 ≤ t)
    (ht : t ≤ 1) : 0 ≤ t • b ∧ t • b ≤ b := by
  constructor
  · intro j
    exact mul_nonneg hp (show 0 ≤ b j from hb j)
  · intro j
    change t * b j ≤ b j
    exact (mul_le_mul_of_nonneg_right ht (show 0 ≤ b j from hb j)).trans_eq (one_mul _)

/-- Strip off half the mass from a large independent neighborhood. -/
theorem high_split {v : ι → ℝ} (hv : 0 ≤ v) (hm : mass v = 1)
    (i : ι) (hi : 1/2 ≤ G.degree v i) : ∃ z, G.Split v z := by
  let n := G.part v i
  let b := v - n
  let a := mass n
  let t := (1/2 : ℝ) / a
  change 1/2 ≤ a at hi
  have ha : 0 < a := by linarith
  have hp : 0 ≤ t := div_nonneg (by norm_num) ha.le
  have ht : t ≤ 1 := (div_le_iff₀ ha).mpr (by linarith)
  have he : t*a = 1/2 := div_mul_cancel₀ _ ha.ne'
  obtain ⟨hn, hnv⟩ := G.part_box hv i
  have hb : 0 ≤ b := sub_nonneg.mpr hnv
  obtain ⟨hz, hzn⟩ := scale_box hn hp ht
  refine ⟨t • n, hz, hzn.trans hnv, ?_, ?_⟩
  · rw [mass_smul, hm]
    exact he
  obtain ⟨j, _, hj⟩ := exists_max_image univ (G.degree b) ⟨i, mem_univ i⟩
  let u := G.degree b j
  have hmax : ∀ k, G.degree b k ≤ u := fun k => hj k (mem_univ k)
  have hc := G.max_degree_envelope hb j hmax
  have hh : G.pair n b ≤ a*u := G.pair_le_max hn hmax
  have hbm : mass b = 1-a := by rw [show b = v-n from rfl, mass_sub, hm]
  rw [hbm] at hc
  change G.cost b ≤ (1-a-u)*u at hc
  have hnn : G.cost n = 0 := G.part_independent v i
  have hnn' : G.pair n n = 0 := by unfold cost at hnn; linarith
  have dec : v = b+n := (sub_add_cancel v n).symm
  have hcost : G.cost v = G.cost b + G.pair n b := by
    calc
      _ = G.cost (b+n) := congrArg G.cost dec
      _ = _ := by rw [cost_add, hnn, G.pair_comm b n, add_zero]
  have hcross : G.pair v n = G.pair n b := by
    calc
      _ = G.pair (b+n) n := congrArg (fun x => G.pair x n) dec
      _ = _ := by rw [pair_add_left, hnn', G.pair_comm b n, add_zero]
  rw [cost_sub, cost_smul, hnn, pair_smul_right, hcross, hcost, hm]
  have hmul := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ht)
  nlinarith only [hc, hmul, congrArg (fun y : ℝ => y*u) he, sq_nonneg (u-1/4)]

private theorem score_split_scalar {a μ h : ℝ} (ha : a < 1/2)
    (hs : 0 ≤ score μ a h) :
    let t := (1/2-a)/(1-a)
    t*h + (t^2+(1-t)^2)*(μ/2-h) ≤ 1/16 := by
  dsimp only
  have hp : 0 < 1-a := by linarith
  have hid : 2*(1-a)^2 * (1/16 - ((1/2-a)/(1-a)*h +
      (((1/2-a)/(1-a))^2 + (1-(1/2-a)/(1-a))^2)*(μ/2-h))) =
      score μ a h := by
    unfold score
    field_simp
    <;> ring
  apply sub_nonneg.mp
  refine le_of_mul_le_mul_left ?_ (show 0 < 2*(1-a)^2 by positivity)
  rw [mul_zero, hid]
  exact hs

theorem low_split {v : ι → ℝ} (hv : 0 ≤ v) (hm : mass v = 1)
    (hall : ∀ i, G.degree v i < 1/2) : ∃ z, G.Split v z := by
  obtain ⟨i, hs⟩ := G.good_site hv hm
  let n := G.part v i
  let b := v - n
  let a := mass n
  let t := (1/2-a)/(1-a)
  have ha : a < 1/2 := hall i
  have hp : 0 < 1-a := by linarith
  have ht : 0 ≤ t := div_nonneg (by linarith) hp.le
  have ht' : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have he : t*(1-a) = 1/2-a := div_mul_cancel₀ _ hp.ne'
  obtain ⟨hn, hnv⟩ := G.part_box hv i
  have hb : 0 ≤ b := sub_nonneg.mpr hnv
  obtain ⟨hz, hzb⟩ := scale_box hb ht ht'
  have dec : n+b = v := by change n + (v-n) = v; abel
  have hbm : mass b = 1-a := by rw [show b = v-n from rfl, mass_sub, hm]
  refine ⟨n + t • b, add_nonneg hn hz, (add_le_add (le_refl n) hzb).trans_eq dec, ?_, ?_⟩
  · rw [mass_add, mass_smul, hbm, he, hm]
    change a + (1/2-a) = 1/2
    ring
  have hnn : G.cost n = 0 := G.part_independent v i
  have hnn' : G.pair n n = 0 := by unfold cost at hnn; linarith
  have hcross : G.pair n b = G.degree (G.dw v) i := by
    change G.pair n (v-n) = _
    rw [pair_sub_right, hnn', sub_zero]
    exact G.pair_part v i
  have hcost : G.cost b = G.pair v v / 2 - G.degree (G.dw v) i := by
    have hh := G.cost_add n b
    rw [dec, hnn, hcross] at hh
    change G.pair v v / 2 = _ at hh
    linarith
  have hcomp : v - (n + t • b) = (1-t) • b := by
    rw [sub_smul, one_smul]; change v - (n + t • b) = v - n - t • b; abel
  rw [hcomp, cost_add, cost_smul, cost_smul, hnn, pair_smul_right,
    hcross, hcost, hm]
  have hsc : t * G.degree (G.dw v) i +
      (t^2+(1-t)^2)*(G.pair v v/2 - G.degree (G.dw v) i) ≤ 1/16 :=
    score_split_scalar (hall i) hs
  nlinarith only [hsc]

theorem unit_split {v : ι → ℝ} (hv : 0 ≤ v) (hm : mass v = 1) :
    ∃ z, G.Split v z := by
  by_cases hh : ∃ i, 1/2 ≤ G.degree v i
  · obtain ⟨i, hi⟩ := hh
    exact G.high_split hv hm i hi
  · exact G.low_split hv hm (fun i => lt_of_not_ge (fun h => hh ⟨i, h⟩))

/-- (29) including the empty and zero-mass cases. -/
theorem bisection {v : ι → ℝ} (hv : 0 ≤ v) : ∃ z, G.Split v z := by
  let m := mass v
  have hm : 0 ≤ m := sum_nonneg fun i _ => hv i
  rcases hm.eq_or_lt with he | hp
  · have hvz : v = 0 := by
      funext i
      have hh : v i ≤ m := single_le_sum (f := v) (fun j _ => hv j) (mem_univ i)
      exact le_antisymm (hh.trans he.ge) (hv i)
    subst v
    exact ⟨0, by simp [Split, mass, cost, pair]⟩
  let r := m⁻¹ • v
  have hr : 0 ≤ r := fun j => mul_nonneg (inv_nonneg.mpr hp.le)
    (show 0 ≤ v j from hv j)
  have hm1 : mass r = 1 := by
    rw [show r = m⁻¹ • v from rfl, mass_smul]
    exact inv_mul_cancel₀ hp.ne'
  have he : m • r = v := by
    change m • (m⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
  obtain ⟨z, hz, hzr, hzm, hcost⟩ := G.unit_split hr hm1
  refine ⟨m • z, ?_, ?_, ?_, ?_⟩
  · intro j
    exact mul_nonneg hp.le (show 0 ≤ z j from hz j)
  · apply le_trans _ he.le
    intro j
    exact mul_le_mul_of_nonneg_left (show z j ≤ r j from hzr j) hp.le
  · rw [mass_smul, hzm, hm1]
    change m * (1/2) = m/2
    ring
  · rw [hm1] at hcost
    have hh : v - m • z = m • (r-z) := by rw [smul_sub, he]
    rw [hh, cost_smul, cost_smul]
    change m^2 * G.cost z + m^2 * G.cost (r-z) ≤ m^2 / 16
    linarith only [mul_le_mul_of_nonneg_left hcost (sq_nonneg m)]

end Erdos128Transfer.Graph
