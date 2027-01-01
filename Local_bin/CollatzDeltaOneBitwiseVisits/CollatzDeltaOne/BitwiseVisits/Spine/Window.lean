import CollatzDeltaOne.BitwiseVisits.Spine.Projection

/-! No global limit law. The analytical input here is a supply of odd
starts at the original deadline, indexed by j in the indicated window.
The window is deliberately wider than the rescaled shell. -/
namespace CollatzDeltaOne.BitwiseVisits.Projection
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 120000

-- U = 2^100. Literal coefficients keep the division linear for omega.
def cut (n : ℕ) : ℕ := (1267650600228229401496703205375 * n) / 2535301200456458802993406410752
def rate : Ratio := ⟨1267650600228229401496703205372, 2535301200456458802993406410752⟩
def fee : Ratio := ⟨36340752559290163754282669, 10^14246⟩
def gain : Ratio := ⟨72681505118580327508565337, 10^14246⟩

private theorem rate_le {n : ℕ} (hn : 1267650600228229401496703205376 ≤ n) :
    rate.val * n ≤ (cut n : ℝ) := by
  unfold Ratio.val rate
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (by decide : 0 < (2535301200456458802993406410752 : ℕ)) :
    (0:ℝ) < ((2535301200456458802993406410752 : ℕ) : ℝ))).mpr
  have he : 1267650600228229401496703205372 * n ≤ cut n * 2535301200456458802993406410752 := by
    unfold cut
    omega
  exact_mod_cast he

private theorem fee_lt : fee.val < mass.val :=
  Ratio.smaller fee mass (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem gain_lt : fastQuote.val < gain.val :=
  Ratio.smaller fastQuote gain (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem check_rate : gain.val ≤ rate.val * (gain.val + 2 * fee.val) := by
  have hr : gain.val + 2 * fee.val =
      (Ratio.mk 145363010237160655017130675 (10^14246)).val := by
    unfold Ratio.val gain fee
    rw [← mul_div_assoc, ← add_div]
    apply congrArg (fun z : ℝ => z / ((10^14246 : ℕ) : ℝ))
    norm_num
  rw [hr, ← Ratio.times_val]
  exact (Ratio.smaller gain (rate.times ⟨145363010237160655017130675, 10^14246⟩)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).le

def hitSet (n : ℕ) : Finset ℕ :=
  (range n).filter (fun j => ∃ k : ℕ, k ≤ deadline n ∧ step^[k] (3*j+2) = 1)

def recent (n : ℕ) : Finset ℕ := (hitSet n).filter (fun j => cut n ≤ j)
def window (n : ℕ) : ℝ := ∑ j ∈ recent n, 1 / ((2:ℝ) * j + 1)

theorem clock_mono {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    deadline m ≤ deadline n := by
  apply Nat.floor_mono
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num : (0:ℝ) ≤ 3)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4/3)))
  exact Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr h)

private theorem part {n : ℕ} (hn : 1267650600228229401496703205376 ≤ n) :
    hits (cut n) + (recent n).card ≤ hits n := by
  have hc : 0 < cut n ∧ cut n ≤ n := by unfold cut; omega
  have hdis : Disjoint (hitSet (cut n)) (recent n) := by
    refine disjoint_left.mpr ?_
    intro j hj hj'
    exact (Nat.not_lt_of_ge (mem_filter.mp hj').2) (mem_range.mp (mem_filter.mp hj).1)
  change (hitSet (cut n)).card + (recent n).card ≤ (hitSet n).card
  rw [← card_union_of_disjoint hdis]
  apply card_le_card
  intro j hj
  rcases mem_union.mp hj with h|h
  · obtain ⟨h₁,k,hk,he⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp h₁).trans_le hc.2),
      k,hk.trans (clock_mono hc.1 hc.2),he⟩
  · exact (mem_filter.mp h).1

private theorem payment_count (n : ℕ) :
    2 * (cut n : ℝ) * window n ≤ ((recent n).card : ℝ) := by
  unfold window
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _j ∈ recent n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hh : (cut n : ℝ) ≤ j := Nat.cast_le.mpr (mem_filter.mp hj).2
      rw [← mul_div_assoc, mul_one]
      apply (div_le_iff₀ (by positivity : 0 < (2:ℝ) * j + 1)).mpr
      linarith
    _ = _ := by simp

/-- Absorb all early cutoffs into a single additive constant. -/
theorem affine (h : Lower window mass.val) :
    ∃ C : ℝ, ∀ n : ℕ, gain.val * n ≤ (hits n : ℝ) + C := by
  have hh : ∀ᶠ n : ℕ in atTop, fee.val ≤ window n := by
    filter_upwards [h (mass.val - fee.val) (sub_pos.mpr fee_lt)] with n hn
    linarith only [hn]
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    (hh.and (eventually_ge_atTop (1267650600228229401496703205376 : ℕ)))
  have hg := Ratio.pos gain (by decide +kernel) (by decide +kernel)
  have hf := Ratio.pos fee (by decide +kernel) (by decide +kernel)
  refine ⟨gain.val * b, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < b
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr small.le) hg.le).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
    obtain ⟨hw,hn⟩ := hb n (le_of_not_gt small)
    have hcut : cut n < n := by unfold cut; omega
    have old := ih (cut n) hcut
    have new := (mul_le_mul_of_nonneg_left hw
      (by positivity : (0:ℝ) ≤ 2 * cut n)).trans (payment_count n)
    have hsum : (hits (cut n) : ℝ) + (recent n).card ≤ hits n := by
      exact_mod_cast part hn
    calc
      _ ≤ rate.val * (gain.val + 2 * fee.val) * n :=
        mul_le_mul_of_nonneg_right check_rate (Nat.cast_nonneg _)
      _ = (gain.val + 2 * fee.val) * (rate.val * n) := by ring
      _ ≤ (gain.val + 2 * fee.val) * (cut n : ℝ) :=
        mul_le_mul_of_nonneg_left (rate_le hn) (by positivity)
      _ ≤ _ := by linarith only [old,new,hsum]

theorem without_limits (a : Lower window mass.val) :
    fastQuote.val < liminf (fun n : ℕ => (hits n : ℝ) / n) atTop ∧
    (1:ℝ) / 2^47239 < liminf (fun n : ℕ => (hits n : ℝ) / n) atTop := by
  obtain ⟨C,hC⟩ := affine a
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (hits n : ℝ) / n) := by
    refine isBoundedUnder_of_eventually_le (a := 1) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr
    rw [one_mul]
    exact_mod_cast hits_le n
  obtain ⟨v,hv,hv'⟩ := exists_between gain_lt
  have hc : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hl : v ≤ liminf (fun n : ℕ => (hits n : ℝ) / n) atTop := by
    refine le_liminf_of_le hb.isCobounded_flip ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      hc.eventually (gt_mem_nhds (sub_pos.mpr hv'))] with n hn he
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have hh := (div_lt_iff₀ hp).mp he
    apply (le_div_iff₀ hp).mpr
    linarith only [hC n,hh]
  exact ⟨hv.trans_le hl, fast_binary.trans (hv.trans_le hl)⟩

end
end CollatzDeltaOne.BitwiseVisits.Projection
