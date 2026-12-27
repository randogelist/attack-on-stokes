import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX39
import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX42
import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX44
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp

/-! BX47. Exact scalar multiplier on the dyadic cells. The gain bound,
noise margin and approximation by tables use no dimension parameter. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next
open Filter Topology
open scoped Classical

def gain (x : ℝ) : ℝ := x * Real.exp (1 - x)

private theorem compare_gain {x y : ℝ} (hy : 0 ≤ y)
    (h : x ≤ y * (x - y + 1)) : gain x ≤ gain y := by
  have hb := h.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) hy)
  calc
    gain x ≤ y * Real.exp (x-y) * Real.exp (1-x) :=
      mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le
    _ = gain y := by rw [mul_assoc, ← Real.exp_add, show x-y+(1-x)=1-y by ring, gain]

theorem gain_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ gain x ∧ gain x ≤ 1 := by
  refine ⟨mul_nonneg hx (Real.exp_pos _).le, ?_⟩
  have h : gain x ≤ gain 1 := compare_gain zero_le_one (by linarith)
  simpa [gain] using h

def qCell : ℝ := Real.exp (3/4) / 4

theorem qCell_pos : 0 < qCell := by unfold qCell; positivity

/-- Rational proof of the strict quarter-unit margin. -/
theorem qCell_margin : 3 * qCell^4 < 1/4 := by
  have hl : (253/256 : ℝ) ≤ Real.exp (-(3/256)) := by
    linarith [Real.add_one_le_exp (-(3/256))]
  have hh := pow_le_pow_left₀ (by norm_num) hl 64
  rw [← Real.exp_nat_mul, show (↑(64:ℕ) : ℝ) * -(3/256) = -(3/4) by norm_num,
    Real.exp_neg] at hh
  have h : Real.exp (3/4) ≤ 32/15 := by
    rw [← one_div] at hh
    have hu := (le_div_iff₀ (Real.exp_pos _)).mp hh
    norm_num at hu
    linarith [Real.exp_pos (3/4)]
  have hq : qCell ≤ 8/15 := by unfold qCell; linarith
  linarith [pow_le_pow_left₀ qCell_pos.le hq 4]

private theorem far_gain : gain 4 ≤ qCell := by
  have hb : (7/4:ℝ) ≤ Real.exp (3/4) := by linarith [Real.add_one_le_exp (3/4)]
  have hp := pow_le_pow_left₀ (by norm_num) hb 4
  rw [← Real.exp_nat_mul, show (↑(4:ℕ) : ℝ)*(3/4) = 3 by norm_num] at hp
  have he : gain 4 ≤ 7/16 := by
    rw [gain, show (1:ℝ)-4 = -3 by norm_num, Real.exp_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    norm_num at hp
    linarith
  unfold qCell
  linarith

def shellRatio (l s : ℕ) : ℝ := (4 : ℝ)^s / 4^l

theorem gain_off {l s : ℕ} (h : s ≠ l) : gain (shellRatio l s) ≤ qCell := by
  rcases lt_or_gt_of_ne h with h | h
  · have hx : shellRatio l s ≤ 1/4 := by
      unfold shellRatio
      rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) h
    have hc : gain (shellRatio l s) ≤ gain (1/4) := compare_gain (by norm_num) (by linarith)
    unfold gain at hc ⊢
    rw [show (1:ℝ)-1/4 = 3/4 by norm_num] at hc
    unfold qCell
    linarith
  · have hx : 4 ≤ shellRatio l s := by
      rw [shellRatio, le_div_iff₀ (by positivity), mul_comm, ← pow_succ]
      exact pow_le_pow_right₀ (by norm_num) h
    exact (compare_gain (y := 4) (by norm_num) (by linarith)).trans far_gain

def cellKernel : ShellKernel where
  value l s := gain (shellRatio l s) ^ (4 * 4^l : ℕ)
  bounds l s := by
    obtain ⟨ha,hb⟩ := gain_bounds (x := shellRatio l s) (by unfold shellRatio; positivity)
    exact ⟨pow_nonneg ha _, pow_le_one₀ ha hb⟩
  peak l := by
    simp [gain, shellRatio]

theorem cell_off {l s : ℕ} (h : s ≠ l) :
    cellKernel.value l s ≤ qCell^(4 * 4^l : ℕ) :=
  pow_le_pow_left₀ (gain_bounds (x := shellRatio l s)
    (by unfold shellRatio; positivity)).1 (gain_off h) _

theorem cell_margin (l : ℕ) : 3 * qCell^(4 * 4^l : ℕ) < 1/4 := by
  have hq : qCell ≤ 1 := by
    by_contra! h
    linarith [one_le_pow₀ (n := 4) h.le, qCell_margin]
  have hl := Nat.mul_le_mul_left 4 (show 1 ≤ (4:ℕ)^l from one_le_pow₀ (by decide))
  rw [mul_one] at hl
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one qCell_pos.le hq hl) (by norm_num)) qCell_margin

theorem cell_envelope (b : Tests) (f g : ℕ → Bool) (l : ℕ) :
    heatMoving shellRank b f g l ≤ cellKernel.observe b f g l ∧
    cellKernel.observe b f g l ≤ max (heatMoving shellRank b f g l)
      (3 * qCell^(4 * 4^l : ℕ)) := by
  refine ⟨cellKernel.below b f g l, csSup_le (Set.range_nonempty _) ?_⟩
  rintro _ ⟨s,rfl⟩
  by_cases h : s = l
  · subst s
    rw [ShellKernel.term, cellKernel.peak, one_mul]
    exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    rw [mul_comm (3:ℝ)]
    exact mul_le_mul (cell_off h) (heat_cost_bounds _ _ _ _).2
      (heat_cost_bounds _ _ _ _).1 (pow_nonneg qCell_pos.le _)

theorem cell_noise (b : Tests) (f g : ℕ → Bool) (l : ℕ) (u : ℝ)
    (hu : |u - cellKernel.observe b f g l| ≤ 1/4) :
    |u - heatMoving shellRank b f g l| < 1/2 := by
  obtain ⟨hl,hh⟩ := cell_envelope b f g l
  have hn : 0 ≤ heatMoving shellRank b f g l := (heat_cost_bounds _ _ _ _).1
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  rcases le_max_iff.mp hh with h | h <;> rw [abs_lt] <;> constructor <;>
    linarith [cell_margin l]

private theorem gain_decay_bound {x : ℝ} (hx : 0 < x) :
    gain x ≤ 4 * Real.exp 1 / x := by
  have hc : x/2 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have he := mul_self_le_mul_self (by positivity) hc
  rw [← Real.exp_add, add_halves] at he
  rw [gain, Real.exp_sub, ← mul_div_assoc, div_le_div_iff₀ (Real.exp_pos _) hx]
  have hm := mul_le_mul_of_nonneg_right he (Real.exp_pos 1).le
  linarith

theorem cell_decay (l : ℕ) : Tendsto (cellKernel.value l) atTop (𝓝 0) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)).const_mul (4 * Real.exp 1 * 4^l)
  rw [mul_zero] at ht
  have hg : Tendsto (fun s => gain (shellRatio l s)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht ?_ ?_
    · exact fun s => (gain_bounds (x := shellRatio l s) (by unfold shellRatio; positivity)).1
    · intro s
      refine le_trans (gain_decay_bound (x := shellRatio l s)
        (by unfold shellRatio; positivity)) (le_of_eq ?_)
      change 4 * Real.exp 1 / ((4:ℝ)^s / 4^l) = 4 * Real.exp 1 * 4^l * (1/4:ℝ)^s
      rw [div_pow, one_pow, div_div_eq_mul_div]
      ring
  change Tendsto (fun s => gain (shellRatio l s) ^ (4 * 4^l : ℕ)) atTop (𝓝 0)
  simpa only [zero_pow (by positivity : (4 * 4^l : ℕ) ≠ 0)] using hg.pow (4 * 4^l : ℕ)

namespace ShellKernel

theorem term_le (K : ShellKernel) (b : Tests) (f g : ℕ → Bool) (l s : ℕ) :
    K.term b f g l s ≤ K.observe b f g l := by
  refine le_csSup ?_ (Set.mem_range_self s)
  refine ⟨3, ?_⟩
  rintro _ ⟨i,rfl⟩
  exact (K.term_bounds b f g l i).2

theorem baseline_le (K : ShellKernel) (b : Tests) (f g : ℕ → Bool) (l : ℕ) :
    K.observe b f f l ≤ K.observe b f g l := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨s,rfl⟩
  refine le_trans ?_ (K.term_le b f g l s)
  unfold term
  apply mul_le_mul_of_nonneg_left _ (K.bounds l s).1
  unfold heatCost
  rw [if_pos (rfl : f (shellRank s) = f (shellRank s))]
  exact add_le_add le_rfl (by split <;> norm_num)

theorem table_limit (K : ShellKernel) (b : Tests) (f : ℕ → Bool) (l : ℕ)
    (hd : Tendsto (K.value l) atTop (𝓝 0)) :
    Tendsto (fun T => K.observe b f (rankTable f T) l) atTop (𝓝 (K.observe b f f l)) := by
  have h0 := (K.term_bounds b f f l l).1.trans (K.term_le b f f l l)
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun T => ha.trans_le (K.baseline_le b f _ l)
  intro a ha
  have hp : 0 < a := h0.trans_lt ha
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((tendsto_order.1 hd).2 (a/6) (by positivity))
  let bound := ∑ s ∈ Finset.range M, shellRank s
  filter_upwards [eventually_gt_atTop bound] with T hT
  have hma : max (K.observe b f f l) (a/2) < a := max_lt ha (by linarith)
  refine lt_of_le_of_lt (csSup_le (Set.range_nonempty _) ?_) hma
  rintro _ ⟨s,rfl⟩
  by_cases hs : s < M
  · have hb : shellRank s ≤ bound :=
      Finset.single_le_sum (f := shellRank) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hs)
    have ht : rankTable f T (shellRank s) = f (shellRank s) :=
      if_pos (hb.trans_lt hT)
    refine le_trans ?_ (le_max_left _ _)
    have he := K.term_le b f f l s
    simpa only [term, heatCost, ht] using he
  · refine le_trans ?_ (le_max_right _ _)
    have hh := hM s (le_of_not_gt hs)
    have hu := mul_le_mul_of_nonneg_left
      (heat_cost_bounds f (rankTable f T) (shellRank s) (frame b l (shellRank s))).2
      (K.bounds l s).1
    exact hu.trans (by linarith)

theorem observation_data (K : ShellKernel) {b : Tests} {ε : ℕ → Bool}
    (hi : IncreasingTests b) (hs : Stabilizes b ε)
    (hd : ∀ l, Tendsto (K.value l) atTop (𝓝 0)) (f : ℕ → Bool) (m : ℕ) :
    ObservationData ε f (K.observe b f) m where
  lower := fun g l => K.baseline_le b f g l
  approx := fun l => K.table_limit b f l (hd l)
  peak := fun g => K.peak_tail hi hs f g m

end ShellKernel

theorem cell_observation (C : DiskCertificates) (f : ℕ → Bool) (m : ℕ) :
    ObservationData C.location.flags f (cellKernel.observe C.location.rows f) m :=
  cellKernel.observation_data C.rows_mono C.location.stabilizes cell_decay f m

end EmporerAllDimensions.HerglotzDynamics.Cross.Next
end
