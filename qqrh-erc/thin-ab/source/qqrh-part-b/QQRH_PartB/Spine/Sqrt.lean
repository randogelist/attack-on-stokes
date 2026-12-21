import QQRH_PartB.Spine.Interval

/-! Exact bisection and convergence for the two moving square-root arguments. -/

namespace QQRHPrimeRootArithmetic.PartB.Enclosure

open Filter Topology

private def SqrtBox (q : ℚ) (a : Bounds) (r : ℚ) : Prop :=
  0 ≤ a.lo ∧ a.lo ≤ a.hi ∧ a.lo ^ 2 ≤ q ∧ q ≤ a.hi ^ 2 ∧ a.hi - a.lo ≤ r

private theorem bisectBox {q r : ℚ} {a : Bounds} (ha : SqrtBox q a r) :
    let c := (a.lo + a.hi) / 2
    SqrtBox q (if c ^ 2 = q then point c
      else if c ^ 2 < q then ⟨c, a.hi⟩ else ⟨a.lo, c⟩) (r * (1/2)) := by
  obtain ⟨h0, hab, hl, hu, hw⟩ := ha
  dsimp only
  split
  · rename_i he
    dsimp only [SqrtBox, point]
    exact ⟨by linarith, le_rfl, he.le, he.ge, by linarith⟩
  · split
    · rename_i he
      dsimp only [SqrtBox]
      exact ⟨by linarith, by linarith, he.le, hu, by linarith⟩
    · rename_i he
      dsimp only [SqrtBox]
      exact ⟨h0, by linarith, hl, le_of_not_gt he, by linarith⟩

private theorem sqrtPointBox (q : ℚ) (hq : 0 ≤ q) (l : ℕ) :
    SqrtBox q (sqrtPoint q l) (max 1 q * (1/2) ^ l) := by
  induction l with
  | zero =>
    rw [sqrtPoint]
    dsimp only [SqrtBox]
    have hm : 1 ≤ max 1 q := le_max_left _ _
    have hm' : q ≤ max 1 q := le_max_right _ _
    refine ⟨le_rfl, hq.trans hm', by simpa using hq, ?_, by simp⟩
    rw [sq]
    exact hm'.trans (le_mul_of_one_le_left (hq.trans hm') hm)
  | succ l ih =>
    rw [pow_succ (1/2 : ℚ) l, ← mul_assoc, sqrtPoint]
    exact bisectBox ih

private theorem sqrtPointBounds (q : ℚ) (hq : 0 ≤ q) (l : ℕ) :
    Encloses (sqrtPoint q l) (Real.sqrt (q : ℝ)) ∧
    ((sqrtPoint q l).hi : ℝ) - ((sqrtPoint q l).lo : ℝ) ≤
      max 1 (q : ℝ) * (1/2 : ℝ) ^ l := by
  obtain ⟨h0, hab, hl, hu, hw⟩ := sqrtPointBox q hq l
  refine ⟨⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · exact_mod_cast hl
  · exact_mod_cast h0.trans hab
  · exact_mod_cast hu
  · simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_max, Rat.cast_pow, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_mono (K := ℝ)) hw

private theorem sqrtPointEnds {a : ℕ → ℚ} {x : ℝ}
    (ha : Tendsto (fun l => (a l : ℝ)) atTop (𝓝 x)) (hx : 0 < x) :
    Ends (fun l => sqrtPoint (a l) l) (Real.sqrt x) := by
  have hh : ∀ᶠ l in atTop, Encloses (sqrtPoint (a l) l) (Real.sqrt (a l : ℝ)) ∧
      ((sqrtPoint (a l) l).hi : ℝ) - ((sqrtPoint (a l) l).lo : ℝ) ≤
        max 1 (a l : ℝ) * (1/2 : ℝ) ^ l := by
    filter_upwards [ha.eventually (lt_mem_nhds hx)] with l hl
    have hl' : 0 < (a l : ℝ) := hl
    exact sqrtPointBounds (a l) (by exact_mod_cast hl'.le) l
  have hrad : Tendsto (fun l => max 1 (a l : ℝ) * (1/2 : ℝ) ^ l) atTop (𝓝 0) := by
    have hmax : Tendsto (fun l => max 1 (a l : ℝ)) atTop (𝓝 (max 1 x)) :=
      (show Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) from
        tendsto_const_nhds).max ha
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1)
    simpa only [mul_zero] using hmax.mul hp
  have hlower := ha.sqrt.sub hrad
  have hupper := ha.sqrt.add hrad
  rw [sub_zero] at hlower
  rw [add_zero] at hupper
  constructor
  · refine hlower.squeeze' ha.sqrt ?_ ?_
    · filter_upwards [hh] with l hl
      try dsimp only
      linarith only [hl.1.2, hl.2]
    · exact hh.mono fun _ hl => hl.1.1
  · refine ha.sqrt.squeeze' hupper ?_ ?_
    · exact hh.mono fun _ hl => hl.1.2
    · filter_upwards [hh] with l hl
      try dsimp only
      linarith only [hl.1.1, hl.2]

theorem Tracks.sqrt {f : ℕ → Option Bounds} {x : ℝ} (hf : Tracks f x) (hx : 0 < x) :
    Tracks (fun l => (f l).bind (sqrtBounds l)) (Real.sqrt x) := by
  refine hf.lift sqrtBounds ?_ ?_
  · intro l _ u v hu hv
    unfold sqrtBounds at hv
    split at hv
    · rename_i hlo
      have hhi : 0 ≤ u.hi := by exact_mod_cast hx.le.trans hu.2
      have h := Option.some.inj hv
      subst v
      exact ⟨(sqrtPointBounds _ hlo l).1.1.trans (Real.sqrt_le_sqrt hu.1),
        (Real.sqrt_le_sqrt hu.2).trans (sqrtPointBounds _ hhi l).1.2⟩
    · contradiction
  · intro u hu
    refine ⟨fun l => ⟨(sqrtPoint (u l).lo l).lo, (sqrtPoint (u l).hi l).hi⟩, ?_, ?_⟩
    · filter_upwards [hu.1.eventually (lt_mem_nhds hx)] with l hl
      have hl' : 0 < ((u l).lo : ℝ) := hl
      have hq : 0 ≤ (u l).lo := by exact_mod_cast hl'.le
      simp only [sqrtBounds, if_pos hq]
    · exact ⟨(sqrtPointEnds (a := fun l => (u l).lo) hu.1 hx).1,
        (sqrtPointEnds (a := fun l => (u l).hi) hu.2 hx).2⟩

end QQRHPrimeRootArithmetic.PartB.Enclosure
