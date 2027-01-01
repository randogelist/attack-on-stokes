import CollatzDeltaOne.FrozenReduction.Spine.Arithmetic

/-!
A deterministic alternative to stopped-walk iteration.
This file has no external Collatz imports. The quantitative discrepancy
estimate is an explicit hypothesis on the independent route.
-/
namespace CollatzDeltaOne.FrozenReduction
noncomputable section
open Real Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

def shareAt (x : ℝ) : ℝ := (count ⌊x⌋₊ : ℝ) / x
def oddShareAt (x : ℝ) : ℝ := ((odds ⌊x⌋₊).card : ℝ) / x

/-- Only one signed progression needs to be controlled. -/
def Discrepancy (N : ℕ) (η : ℝ) : Prop :=
  ∀ x : ℝ, (N : ℝ) ≤ x →
    |oddShareAt x - shareAt (3/2*x) / 2| ≤ η * log N / (20 * (log x)^2)

private theorem drift (z : ℝ) (hz : 0 < z) :
    log (z/2) + log (3/2*z) ≤ 2*log z - 1/10 := by
  rw [Real.log_div hz.ne' (by norm_num), Real.log_mul (by norm_num) hz.ne']
  linarith only [Real.log_two_gt_d9,
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3/2)]

/-- A strict deficit would generate an unbounded descending sequence after
tilting by a small positive multiple of log. -/
private theorem minimum (G : ℝ → ℝ) {y m B : ℝ} (hy : 1 < y)
    (lo : ∀ z, y ≤ z → B ≤ G z)
    (start : ∀ z, y ≤ z → z ≤ 2*y → m ≤ G z)
    (mean : ∀ z, 2*y < z → G (z/2) + G (3/2*z) ≤ 2*G z)
    (x : ℝ) (hx : y ≤ x) : m ≤ G x := by
  by_contra! bad
  let c := (m - G x) / (log x + 1)
  have hl : 0 < log x := Real.log_pos (hy.trans_le hx)
  have hc : 0 < c := div_pos (sub_pos.mpr bad) (by positivity)
  let H := fun z : ℝ => G z + c * log z
  have below : H x < m := by
    have e : c * (log x + 1) = m - G x :=
      div_mul_cancel₀ (m - G x) (by positivity : log x + 1 ≠ 0)
    dsimp only [H]
    linarith only [e,hc]
  have liftH (z : ℝ) (hz : y ≤ z) : G z ≤ H z :=
    le_add_of_nonneg_right (mul_nonneg hc.le (Real.log_pos (hy.trans_le hz)).le)
  have nextStep (z : ℝ) (hz : y ≤ z) (hu : H z < m) :
      ∃ w, y ≤ w ∧ H w ≤ H z - c/20 := by
    have hz' : 2*y < z := by
      by_contra! he
      exact (not_lt.mpr ((start z hz he).trans (liftH z hz))) hu
    have hp : 0 < z := by linarith
    have he : H (z/2) + H (3/2*z) ≤ 2 * H z - c/10 := by
      dsimp only [H]
      linarith only [mean z hz', mul_le_mul_of_nonneg_left (drift z hp) hc.le]
    by_cases h : H (z/2) ≤ H z - c/20
    · exact ⟨z/2, by linarith, h⟩
    · exact ⟨3/2*z, by linarith, by linarith only [he,h]⟩
  have chain (n : ℕ) : ∃ z, y ≤ z ∧ H z ≤ H x - (n : ℝ) * (c/20) := by
    induction n with
    | zero => exact ⟨x,hx,by simp⟩
    | succ n ih =>
      obtain ⟨z,hz,hu⟩ := ih
      have hn : (0 : ℝ) ≤ (n : ℝ) * (c/20) := by positivity
      obtain ⟨w,hw,hlw⟩ := nextStep z hz (by linarith only [hu,below,hn])
      refine ⟨w, hw, ?_⟩
      rw [Nat.cast_succ]
      linarith only [hu,hlw]
  obtain ⟨n, hn⟩ := exists_nat_gt ((H x - B) / (c/20))
  have hd := (div_lt_iff₀ (by positivity : 0 < c/20)).mp hn
  obtain ⟨z,hz,hu⟩ := chain n
  linarith only [hd,hu,(lo z hz).trans (liftH z hz)]

private theorem tangent {a s t : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (ht : 0 < t) :
    a/s + (a/s^2) * (s-t) ≤ a/t := by
  have h : 0 ≤ a * (s-t)^2 := mul_nonneg ha (sq_nonneg _)
  field_simp
  <;> nlinarith only [h]

private theorem compensate (a z : ℝ) (ha : 0 ≤ a) (hz : 2 < z) :
    2*(a/log z) + 2*(a/(20*(log z)^2)) ≤
      a/log (z/2) + a/log (3/2*z) := by
  have hs := Real.log_pos (show 1 < z by linarith)
  have ht := Real.log_pos (show 1 < z/2 by linarith)
  have hu := Real.log_pos (show 1 < 3/2*z by linarith)
  have hd := mul_le_mul_of_nonneg_left (drift z (by linarith))
    (div_nonneg ha (sq_nonneg (log z)))
  rw [show 2*(a/(20*(log z)^2)) = (a/(log z)^2)*(1/10) by field_simp <;> ring]
  linarith only [hd, tangent ha hs ht, tangent ha hs hu]

private theorem halves (x : ℝ) (hx : 0 < x) :
    shareAt (x/2) / 2 + oddShareAt x ≤ shareAt x := by
  have hi : ⌊x/2⌋₊ ≤ ⌊x⌋₊ / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    apply Nat.le_floor
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mp (Nat.floor_le (by positivity))
  have hs : count ⌊x/2⌋₊ + (odds ⌊x⌋₊).card ≤ count ⌊x⌋₊ := by
    rw [add_comm]
    exact (Nat.add_le_add (le_refl _) (count_mono hi)).trans (all_split _)
  unfold shareAt oddShareAt
  have cancel (t : ℝ) : t / (x/2) / 2 = t / x := by field_simp <;> ring
  rw [cancel]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hx.le
  exact_mod_cast hs

private theorem first_band (y z : ℝ) (hy : 0 < y) (hz : y ≤ z) (hu : z ≤ 2*y) :
    shareAt y / 2 ≤ shareAt z := by
  have h : (count ⌊y⌋₊ : ℝ) ≤ (count ⌊z⌋₊ : ℝ) :=
    Nat.cast_le.mpr (count_mono (Nat.floor_mono hz))
  unfold shareAt
  have e (t : ℝ) : t / y / 2 = t / (2*y) := by field_simp <;> ring
  rw [e]
  exact (div_le_div_of_nonneg_right h (by positivity : 0 ≤ 2*y)).trans
    (div_le_div_of_nonneg_left (by positivity) (hy.trans_le hz) hu)

/-- The signed error at one scale and the lower recurrence at all larger
scales suffice. No independence of successive bits of an actual orbit. -/
theorem finite_transfer {N T : ℕ} {η δ : ℝ} (hn : 4 ≤ N) (he : 0 ≤ η)
    (hg : Discrepancy N η) (hd : HasDensity δ) :
    ((timedOdds N T).card : ℝ) / N - 2*η ≤ δ := by
  let y : ℝ := 3/2*(N : ℝ)
  let a := η * log N
  let G := fun z : ℝ => shareAt z - a / log z
  have hn' : 4 ≤ (N : ℝ) := by exact_mod_cast hn
  have hp : (0 : ℝ) < N := by linarith
  have hy : 1 < y := by unfold y; linarith
  have hny : (N : ℝ) ≤ y := by unfold y; linarith
  have hl : 1 < log N := by
    have hu := Real.log_le_log (by norm_num : (0 : ℝ) < 2^2)
      (show (2 : ℝ)^2 ≤ N by norm_num <;> linarith)
    rw [Real.log_pow] at hu
    norm_num at hu
    linarith only [hu, Real.log_two_gt_d9]
  have ha : 0 ≤ a := mul_nonneg he (by linarith)
  have pay (z : ℝ) (hz : y ≤ z) : a / log z ≤ η := by
    have hu := Real.log_le_log hp (hny.trans hz)
    exact (div_le_iff₀ (by linarith : 0 < log z)).mpr (mul_le_mul_of_nonneg_left hu he)
  have lo (z : ℝ) (hz : y ≤ z) : -η ≤ G z := by
    have hs : 0 ≤ shareAt z :=
      div_nonneg (Nat.cast_nonneg _) (hp.le.trans (hny.trans hz))
    dsimp only [G]
    linarith only [hs,pay z hz]
  have hb : ((timedOdds N T).card : ℝ) / N ≤ shareAt y / 2 + η := by
    have hc : ((timedOdds N T).card : ℝ) / N ≤ oddShareAt N := by
      unfold oddShareAt
      rw [Nat.floor_natCast]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (timed_subset N T))) hp.le
    have hg' : oddShareAt N - shareAt y / 2 ≤ a / (20*(log N)^2) :=
      (le_abs_self _).trans (hg _ le_rfl)
    have hu : a / (20*(log N)^2) ≤ η := by
      have hh : 0 < log N := by linarith
      apply (div_le_iff₀ (by positivity : 0 < 20 * (log N)^2)).mpr
      exact mul_le_mul_of_nonneg_left (by nlinarith : log N ≤ 20 * (log N)^2) he
    linarith only [hc,hg',hu]
  have start (z : ℝ) (hz : y ≤ z) (hu : z ≤ 2*y) :
      ((timedOdds N T).card : ℝ) / N - 2*η ≤ G z := by
    dsimp only [G]
    linarith only [hb, pay z hz, first_band y z (by linarith) hz hu]
  have mean (z : ℝ) (hz : 2*y < z) :
      G (z/2) + G (3/2*z) ≤ 2*G z := by
    have hg' : -(oddShareAt z - shareAt (3/2*z) / 2) ≤ a / (20*(log z)^2) :=
      (neg_le_abs _).trans (hg z (by linarith))
    have hh := halves z (by linarith)
    have hcomp := compensate a z ha (by linarith)
    dsimp only [G]
    linarith only [hg',hh,hcomp]
  unfold HasDensity at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop y)] with n hnz
  have hm := minimum G hy lo start mean (n : ℝ) hnz
  have hle : G n ≤ shareAt n := sub_le_self _
    (div_nonneg ha (Real.log_pos (hy.trans_le hnz)).le)
  simpa only [shareAt, Nat.floor_natCast] using hm.trans hle

theorem frozen_of_witness {v : ℕ} {δ : ℝ} (hv : 2 ≤ v)
    (hw : WitnessAt v) (hd : HasDensity δ) (hu : δ ≤ 1)
    (hg : Discrepancy (2^v) ((1 : ℝ) / 2^53360 / 2)) : Frozen := by
  have hn : 4 ≤ (2 : ℕ)^v := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hv
  have ht := finite_transfer (T := 8*v) (η := (1 : ℝ) / 2^53360 / 2) hn (by positivity) hg hd
  have hh := witness_margin.trans_le (witness_ratio hw)
  have hm (x y z ε : ℝ) (h1 : x + ε < y) (h2 : y - 2*(ε/2) ≤ z) :
      x < z := by linarith
  exact ⟨δ, hd, dyadic_lt_frozen, hm _ _ _ _ hh ht, hu⟩

end
end CollatzDeltaOne.FrozenReduction
