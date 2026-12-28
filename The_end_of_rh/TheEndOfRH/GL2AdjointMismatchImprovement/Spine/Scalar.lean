import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Counting

/-! Recover the scalar prime ideal asymptotic from the constant Gram entry.
A cutoff T^(1/c), c > 1, treats intervals starting at zero as well. -/
set_option autoImplicit false
noncomputable section
namespace GL2Improvement.Places
open Filter
open scoped Topology Classical
variable {V : Type*} (R : Places V) {a b : ℝ}

private theorem split_count {c X : ℝ} (hc : 1 < c) (hT : 1 < b*X) :
    Real.log (b*X) * R.count false a b (fun _ => 1) X ≤
      c * (∑ i ∈ R.band a b X, R.weight i) +
      (Real.log (b*X) / Real.log 2) *
        (∑ i ∈ R.cut ((b*X)^c⁻¹), R.weight i) := by
  let t := (b*X)^c⁻¹
  have hc0 : 0 < c := zero_lt_one.trans hc
  have ht := Real.rpow_pos_of_pos (zero_lt_one.trans hT) c⁻¹
  have hL := Real.log_pos hT
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnon := (div_pos hL h2).le
  have hsub : (R.band a b X).filter (fun i => i ∈ R.cut t) ⊆ R.cut t :=
    fun i hi => (Finset.mem_filter.mp hi).2
  have hcut := Finset.sum_le_sum_of_subset_of_nonneg (f := R.weight) hsub
    (fun i _ _ => R.weight_nonneg i)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcut hnon))
  unfold count
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hn : 0 ≤ c * R.weight i := mul_nonneg hc0.le (R.weight_nonneg i)
  have hs : 0 ≤ Real.log (b*X) / Real.log 2 * (if i ∈ R.cut t then R.weight i else 0) := by
    apply mul_nonneg hnon
    split
    · exact R.weight_nonneg i
    · exact le_rfl
  by_cases hk : R.keep false i
  · rw [if_pos hk, mul_one]
    by_cases hm : i ∈ R.cut t
    · rw [if_pos hm]
      have hq : Real.log 2 ≤ R.weight i :=
        Real.log_le_log (by norm_num) (by exact_mod_cast R.two i.1)
      apply le_add_of_nonneg_of_le hn
      calc
        _ = Real.log (b*X) / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ h2.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hq hnon
    · have hq : t < (R.q i.1 : ℝ) := by
        simpa only [R.mem, hk.1, zero_add, pow_one, not_le] using hm
      apply le_add_of_le_of_nonneg _ hs
      have hh := Real.log_le_log ht hq.le
      rw [Real.log_rpow (zero_lt_one.trans hT)] at hh
      calc
        _ = c * (c⁻¹ * Real.log (b*X)) := (mul_inv_cancel_left₀ hc0.ne' _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hh hc0.le
  · rw [if_neg hk, mul_zero]
    exact add_nonneg hn hs

private def smallNorm (R : Places V) (a b c X : ℝ) : ℝ :=
  (b/(b-a)) * (Real.log (b*X) / ((b*X) ^ (1-c⁻¹))) *
    (R.mean ((b*X)^c⁻¹) (fun _ => 1) / Real.log 2) +
  (b/(b-a)) * (Real.log (b*X) / (b*X)) * R.omitted.length

private theorem small_limit (hb : 0 < b) (a : ℝ) {c : ℝ} (hc : 1 < c)
    (h1 : Moment R.mean (fun _ => 1) 1) :
    Tendsto (R.smallNorm a b c) atTop (𝓝 0) := by
  have hc0 := zero_lt_one.trans hc
  have htop : Tendsto (fun X : ℝ => b*X) atTop atTop := tendsto_id.const_mul_atTop hb
  have hpow := (tendsto_rpow_atTop (inv_pos.mpr hc0)).comp htop
  have hlog := (isLittleO_log_rpow_atTop
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hc))).tendsto_div_nhds_zero.comp htop
  have hlog' := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.comp htop
  unfold Moment at h1
  have hmain := (hlog.const_mul (b/(b-a))).mul ((h1.comp hpow).div_const (Real.log 2))
  have hbad := (hlog'.const_mul (b/(b-a))).mul_const (R.omitted.length:ℝ)
  delta smallNorm
  simpa only [Function.comp_def, Real.rpow_one, mul_zero, zero_mul, zero_add]
    using hmain.add hbad

set_option maxHeartbeats 1000000 in
private theorem normalized_upper {c X : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hc : 1 < c) (hx : 0 < X) (hT : 1 < b*X) :
    scale a b X * R.total a b X ≤
      c * intervalMean R.mean a b X (fun _ => 1) + R.smallNorm a b c X := by
  have hb := ha.trans_lt hab
  have hD := sub_pos.mpr hab
  have hL := Real.log_pos hT
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : R.extra a b X ≤ (R.omitted.length:ℝ) := by
    unfold extra
    apply Nat.cast_le.mpr
    exact List.length_filter_le _ R.omitted
  have hh := add_le_add (R.split_count (a := a) hc hT) (mul_le_mul_of_nonneg_left he hL.le)
  unfold scale total
  rw [div_mul_eq_mul_div, mul_add]
  refine (div_le_div_of_nonneg_right hh (mul_pos hD hx).le).trans (le_of_eq ?_)
  rw [R.band_mean hab hx]
  have e := R.times_mean ((b*X)^c⁻¹) (fun _ => 1)
  simp only [mul_one] at e ⊢
  rw [← e]
  unfold smallNorm
  rw [Real.rpow_sub (zero_lt_one.trans hT), Real.rpow_one]
  field_simp [hx.ne', hb.ne', hD.ne', h2.ne', (Real.rpow_pos_of_pos (zero_lt_one.trans hT) c⁻¹).ne']
  <;> ring

/-- Derive the denominator asymptotic. The scalar prime ideal theorem is
not required separately if the discarded log mass vanishes. -/
theorem counts_of_tail {x y : V × ℕ → ℝ} {s : Prop} (G : GramAt R.mean x y s)
    (ha : 0 ≤ a) (hab : a < b)
    (htail : Tendsto (R.discarded a b) atTop (𝓝 0)) :
    R.CountInputs a b := by
  refine ⟨?_,htail⟩
  have hb := ha.trans_lt hab
  have ht : Tendsto (fun X : ℝ => b*X) atTop atTop := tendsto_id.const_mul_atTop hb
  have hm : Tendsto (fun X => intervalMean R.mean a b X (fun _ => 1)) atTop (𝓝 1) :=
    (G.interval ha hab).unitMass
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro l hl
    have tend := hm.sub htail
    rw [sub_zero] at tend
    filter_upwards [(tendsto_order.1 tend).1 l hl, eventually_gt_atTop (0:ℝ),
      ht.eventually (eventually_gt_atTop 1)] with X hX hx hT
    have hu : InUnit (fun _ : V × ℕ => (1:ℝ)) := fun _ => ⟨zero_le_one, le_rfl⟩
    have hp := R.dominate false hab hx hu
    have hs : 0 ≤ scale a b X :=
      (div_pos (Real.log_pos hT) (mul_pos (sub_pos.mpr hab) hx)).le
    apply lt_of_lt_of_le hX
    exact (sub_le_iff_le_add.mpr hp).trans
      (mul_le_mul_of_nonneg_left (R.count_le false a b X hu).2 hs)
  · intro u hu
    obtain ⟨c,hc,hcu⟩ := exists_between hu
    have tend := (hm.const_mul c).add (R.small_limit hb a hc G.unitMass)
    rw [mul_one, add_zero] at tend
    filter_upwards [(tendsto_order.1 tend).2 u hcu, eventually_gt_atTop (0:ℝ),
      ht.eventually (eventually_gt_atTop 1)] with X hX hx hT
    exact lt_of_le_of_lt (R.normalized_upper ha hab hc hx hT) hX

end GL2Improvement.Places
end
