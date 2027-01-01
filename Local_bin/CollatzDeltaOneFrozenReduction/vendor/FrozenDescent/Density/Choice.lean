/- Adapted from Level.Descent.Density.Choice by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Density.Climb
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

/-! A fixed precision window which controls the limit. -/

@[expose] public section
namespace CollatzLocal.Descent
open Finset Filter Topology

variable {F : ℕ → Prop} {m : ℕ}

theorem stretch_top : Tendsto stretch atTop atTop := by
  have ha : 0 < firstScale := by unfold firstScale; positivity
  exact tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_right (3 ^ t) ha)
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3 : ℕ)))

theorem reserve_limit (m : ℕ) : Tendsto (reserve m) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℕ => (m : ℝ) + t + 4999) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : ℝ) ≤ (m : ℝ) + n + 4999 by
      linarith [Nat.cast_nonneg (α := ℝ) m]) tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun t : ℕ => (stretch t : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp stretch_top
  unfold reserve
  simpa only [add_zero] using (tendsto_const_nhds (x := (47000 : ℝ)) |>.div_atTop h).add
    (tendsto_const_nhds (x := (10000 : ℝ)) |>.div_atTop h')

theorem ledger_limit (hf : Stable F) (lo : 87000 ≤ m) (hi : m ≤ 112000) :
    ∃ L ≤ ledger F m 0 + 0.52, Tendsto (ledger F m) atTop (𝓝 L) := by
  let U t := ledger F m t + reserve m t
  have ha : Antitone U := by
    intro i j h
    dsimp [U]
    linarith only [ledger_diff hf lo hi h, le_abs_self (ledger F m j - ledger F m i)]
  have hb : BddBelow (Set.range U) := by
    refine ⟨ledger F m 0 - reserve m 0,?_⟩
    rintro _ ⟨i,rfl⟩
    have hk : 0 ≤ reserve m i := add_nonneg (div_nonneg (by norm_num) (by positivity))
      (div_nonneg (by norm_num) (Nat.cast_nonneg _))
    dsimp [U]
    linarith only [hk, ledger_diff hf lo hi (Nat.zero_le i),
      neg_le_abs (ledger F m i - ledger F m 0)]
  refine ⟨⨅ t, U t, (ciInf_le hb 0).trans (add_le_add_right (reserve_start lo) _), ?_⟩
  simpa only [U, add_sub_cancel_right, sub_zero] using
    (tendsto_atTop_ciInf ha hb).sub (reserve_limit m)

private theorem ledger_span (F : ℕ → Prop) (m : ℕ) :
    ledger F m 0 = ∑ k ∈ Ico m (m + 5000), net F firstScale k := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [ledger, stretch, pow_zero, one_mul, Nat.add_zero, slab]

theorem ledger_start (F : ℕ → Prop) :
    ledger F 87000 0 + ledger F 92000 0 + ledger F 97000 0 + ledger F 102000 0 +
    ledger F 107000 0 + ledger F 112000 0 =
      ∑ k ∈ Ico 87000 117000, net F firstScale k := by
  simp only [ledger_span]
  rw [sum_Ico_consecutive _ (by decide : 87000 ≤ (92000 : ℕ)) (by decide : 92000 ≤ (97000 : ℕ)),
    sum_Ico_consecutive _ (by decide : 87000 ≤ (97000 : ℕ)) (by decide : 97000 ≤ (102000 : ℕ)),
    sum_Ico_consecutive _ (by decide : 87000 ≤ (102000 : ℕ)) (by decide : 102000 ≤ (107000 : ℕ)),
    sum_Ico_consecutive _ (by decide : 87000 ≤ (107000 : ℕ)) (by decide : 107000 ≤ (112000 : ℕ)),
    sum_Ico_consecutive _ (by decide : 87000 ≤ (112000 : ℕ)) (by decide : 112000 ≤ (117000 : ℕ))]

theorem choose_ledger {A : ℝ} (hf : Stable F) (hA : BandCost F A) :
    ∃ m, 87000 ≤ m ∧ m ≤ 112000 ∧ ∃ L ≤ A / 6 + 0.531,
      Tendsto (ledger F m) atTop (𝓝 L) := by
  have h : ∃ m, 87000 ≤ m ∧ m ≤ 112000 ∧ ledger F m 0 ≤ A / 6 + 0.011 := by
    by_contra! hn
    have hi := (ledger_start F).trans_le (starting_net hf hA)
    linarith only [hi, hn 87000 (by decide) (by decide), hn 92000 (by decide) (by decide),
      hn 97000 (by decide) (by decide), hn 102000 (by decide) (by decide),
      hn 107000 (by decide) (by decide), hn 112000 (by decide) (by decide)]
  obtain ⟨m,hm,hu,hp⟩ := h
  obtain ⟨L,hL,ht⟩ := ledger_limit hf hm hu
  exact ⟨m,hm,hu,L,by linarith,ht⟩

end CollatzLocal.Descent
end
