import CollatzDeltaOne.Spine.Ordinary

/-! Natural densities through X, for positive starts and the ordinary orbit.
The two counting functions use the project's exclusive cutoff X + 1. -/
namespace CollatzDeltaOne.Fixed
open Filter Topology CollatzDensity DensityCounts
set_option autoImplicit false

noncomputable def badShare (X : ℕ) : ℝ :=
  (count Bad (X+1) : ℝ) / (X : ℝ)

theorem partition (X : ℕ) : count Bad (X+1) + count hit (X+1) = X := by
  classical
  have he : Finset.Icc 1 X \ Inverse.hits X = (members Bad (X+1)).toFinset := by
    ext n
    rw [Finset.mem_sdiff, Finset.mem_Icc, mem_hits, List.mem_toFinset, mem_members,
      Nat.lt_succ_iff]
    change ((0 < n ∧ n ≤ X) ∧ ¬(n ≤ X ∧ 0 < n ∧ OrdinaryTerminates n)) ↔
      (n ≤ X ∧ 0 < n ∧ ¬CollatzAP.Terminates n)
    rw [terminates_iff_ordinary]
    tauto
  have hs : Inverse.hits X ⊆ Finset.Icc 1 X := Finset.filter_subset _ _
  have h := Finset.card_sdiff_add_card_eq_card hs
  rw [he, List.toFinset_card_of_nodup (members_nodup _ _), hits_count, Nat.card_Icc] at h
  simpa only [count, Nat.add_sub_cancel] using h

theorem bad_limit {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) :
    Tendsto badShare atTop (𝓝 (1 - δ)) := by
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply (hone.sub ht).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hx
  have hx' : (0 : ℝ) < X := Nat.cast_pos.mpr hx
  have hsum : (count Bad (X+1) : ℝ) + (count hit (X+1) : ℝ) = X := by
    exact_mod_cast partition X
  change 1 - share X = badShare X
  rw [sub_eq_iff_eq_add, share, badShare, ← add_div, hsum, div_self hx'.ne']

/-- The project supplies an integer lower bound with an exclusive cutoff.
It gives a positive limit as soon as the inclusive proportions converge. -/
theorem positive_of_lower {p : ℕ → Prop} {d : ℝ} (hl : PositiveLower p)
    (ht : Tendsto (fun X : ℕ => (count p (X+1) : ℝ) / (X : ℝ)) atTop (𝓝 d)) :
    0 < d := by
  obtain ⟨c, _, N, hN⟩ := hl
  have hbound : 1 ≤ (c : ℝ) * d := by
    apply ge_of_tendsto (ht.const_mul (c : ℝ))
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (0 : ℕ)] with X hX hp
    have hu : X ≤ c * count p (X+1) :=
      (Nat.le_succ X).trans (hN _ (hX.trans (Nat.le_succ X)))
    change (1 : ℝ) ≤ (c : ℝ) * ((count p (X+1) : ℝ) / (X : ℝ))
    rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hp : (0 : ℝ) < X), one_mul]
    exact_mod_cast hu
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg c) h))
    (zero_lt_one.trans_le hbound)

/-- The density-one implication uses the predecessor premise at other
targets, since a hypothetical counterexample need not be a predecessor of 1. -/
theorem one_iff_ordinary {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ))
    (hp : PredecessorDensity) : δ = 1 ↔ OrdinaryCollatz := by
  have hb := bad_limit ht
  constructor
  · intro he n hn
    by_contra hf
    have hbad : Bad n := ⟨hn, fun h => hf ((terminates_iff_ordinary n).mp h)⟩
    have hpos := positive_of_lower (bad_positiveLower hp hbad) hb
    exact hpos.ne' (sub_eq_zero.mpr he.symm)
  · intro hc
    have hz : Tendsto badShare atTop (𝓝 0) := by
      have he : badShare = fun _ => 0 := by
        funext X
        have hempty : members Bad (X+1) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro n hn
          have hbad := ((mem_members _ _ _).mp hn).2
          exact hbad.2 ((terminates_iff_ordinary n).mpr (hc n hbad.1))
        simp [badShare, count, hempty]
      rw [he]
      exact tendsto_const_nhds
    exact (sub_eq_zero.mp (tendsto_nhds_unique hb hz)).symm

end CollatzDeltaOne.Fixed
