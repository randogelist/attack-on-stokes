import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Primes

/-! No assumption here involves a Hecke trace or disagreement set.
The scalar inputs concern all prime ideals and all omitted powers. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement.Places
open Filter
open scoped Topology Classical
variable {V : Type*} (R : Places V) {a b : ℝ}

structure CountInputs (a b : ℝ) : Prop where
  scalar : Tendsto (fun X => scale a b X * R.total a b X) atTop (𝓝 1)
  tail : Tendsto (R.discarded a b) atTop (𝓝 0)

/-- Dominating the weighted sum does not require bounded Satake parameters. -/
theorem dominate (d : Bool) {X : ℝ} (hab : a < b) (hx : 0 < X)
    {f : V × ℕ → ℝ} (hf : InUnit f) :
    intervalMean R.mean a b X f ≤
      scale a b X * R.count d a b f X + R.discarded a b X := by
  rw [R.band_mean hab hx]
  unfold scale discarded count
  rw [div_mul_eq_mul_div₀, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (mul_pos (sub_pos.mpr hab) hx).le
  apply Finset.sum_le_sum
  intro i hi
  by_cases hk : R.keep d i
  · have hq : (R.q i.1 : ℝ) ≤ b*X := by
      simpa only [hk.1, zero_add, pow_one] using ((R.mem_band i a b X).mp hi).2
    have hpos : (0:ℝ) < R.q i.1 := by
      exact_mod_cast (show 0 < R.q i.1 by have := R.two i.1; omega)
    rw [if_pos hk]
    apply le_add_of_le_of_nonneg
    · exact mul_le_mul_of_nonneg_right (Real.log_le_log hpos hq) (hf i).1
    · split
      · exact le_rfl
      · exact R.weight_nonneg i
  · have h' : ¬ R.keep true i := fun h =>
      hk ⟨h.1, fun _ => h.2 rfl⟩
    rw [if_neg hk, if_neg h', mul_zero, zero_add]
    exact mul_le_of_le_one_right (R.weight_nonneg i) (hf i).2

theorem complement (d : Bool) (a b X : ℝ) (f : V × ℕ → ℝ) :
    R.count d a b ((fun _ => 1) - f) X + R.count d a b f X ≤ R.total a b X := by
  unfold total
  refine le_add_of_le_of_nonneg ?_ (by unfold extra; positivity)
  unfold count
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : R.keep d i
  · have h' : R.keep false i := ⟨h.1, by simp⟩
    rw [if_pos h, if_pos h, if_pos h', Pi.sub_apply, sub_add_cancel]
  · rw [if_neg h, if_neg h]
    split <;> norm_num

theorem count_error (ha : 0 ≤ a) (hab : a < b)
    (F : R.CountInputs a b) (mass : Moment (intervalMean R.mean a b) (fun _ => 1) 1)
    (d : Bool) (f : V × ℕ → ℝ) (hf : InUnit f) :
    Tendsto (fun X => R.proportion d a b f X - intervalMean R.mean a b X f)
      atTop (𝓝 0) := by
  let U := fun X => scale a b X * R.total a b X
  let W := intervalMean R.mean a b
  let D := R.discarded a b
  let err := fun X => |U X - 1| + D X
  have hU : Tendsto U atTop (𝓝 1) := F.scalar
  have he : Tendsto err atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, add_zero] using
      ((hU.sub_const 1).abs.add F.tail)
  have hw : Tendsto (fun X => W X (fun _ => 1)) atTop (𝓝 1) := mass
  have hu : Tendsto (fun X => 1 - W X (fun _ => 1) + err X) atTop (𝓝 0) := by
    simpa only [sub_self, add_zero] using (hw.const_sub 1).add he
  have hl : Tendsto (fun X => -err X) atTop (𝓝 0) := by
    simpa only [neg_zero] using he.neg
  have htop : Tendsto (fun X : ℝ => b*X) atTop atTop :=
    tendsto_id.const_mul_atTop (ha.trans_lt hab)
  have bounds : ∀ᶠ X in atTop,
      -err X ≤ R.proportion d a b f X - W X f ∧
      R.proportion d a b f X - W X f ≤ 1 - W X (fun _ => 1) + err X := by
    filter_upwards [eventually_gt_atTop (0:ℝ), htop.eventually (eventually_gt_atTop 1),
      (tendsto_order.1 hU).1 0 zero_lt_one] with X hx hbx hUpos
    have hs : 0 < scale a b X := div_pos (Real.log_pos hbx) (mul_pos (sub_pos.mpr hab) hx)
    have ht : 0 < R.total a b X := by
      change 0 < scale a b X * R.total a b X at hUpos
      exact pos_of_mul_pos_right hUpos hs.le
    have aux (g : V × ℕ → ℝ) (hg : InUnit g) :
        W X g ≤ R.proportion d a b g X + err X := by
      obtain ⟨h0,h1⟩ := R.count_le d a b X hg
      let p := R.proportion d a b g X
      have hp : 0 ≤ p := div_nonneg h0 ht.le
      have hp' : p ≤ 1 := (div_le_one ht).mpr h1
      have hid : scale a b X * R.count d a b g X = U X * p := by
        dsimp only [p, proportion, U]
        rw [mul_assoc, mul_div_cancel₀ _ ht.ne']
      have hcomp := (mul_le_mul_of_nonneg_right (le_abs_self (U X - 1)) hp).trans
        (mul_le_of_le_one_right (abs_nonneg _) hp')
      refine (R.dominate d hab hx hg).trans ?_
      rw [hid]
      change U X * p + D X ≤ p + (|U X - 1| + D X)
      linarith only [hcomp]
    have hlo := aux f hf
    let g : V × ℕ → ℝ := (fun _ => 1) - f
    have hg : InUnit g := by
      intro i
      change 0 ≤ 1 - f i ∧ 1 - f i ≤ 1
      exact ⟨sub_nonneg.mpr (hf i).2, sub_le_self _ (hf i).1⟩
    have hhi := aux g hg
    have hsub : W X g = W X (fun _ => 1) - W X f := map_sub _ _ _
    have hsum : R.proportion d a b g X + R.proportion d a b f X ≤ 1 := by
      unfold proportion
      rw [← add_div]
      exact (div_le_one ht).mpr (R.complement d a b X f)
    constructor
    · linarith only [hlo]
    · linarith only [hhi, hsum, hsub]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (bounds.mono fun _ h => h.1) (bounds.mono fun _ h => h.2)

end GL2Improvement.Places
end
