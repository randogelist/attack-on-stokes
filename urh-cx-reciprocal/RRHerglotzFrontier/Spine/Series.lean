import RRHerglotzFrontier.Spine.Control
import RRHerglotzFrontier.Spine.Selection

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace URHConditional.RRHerglotzFrontier

open Filter S01Core
open scoped Topology

private theorem harmonic_add_one (k : ℕ) :
    harmonic (k+1) = 1 / ((k : ℚ)+1) + harmonic k := by
  have he : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  unfold harmonic
  rw [he, Finset.sum_insert (by simp), Nat.cast_add, Nat.cast_one]


private theorem reciprocal_hasSum (k : ℕ) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1 + k) -
      1 / ((n : ℝ) + 1 + (k+1 : ℕ))) (1 / ((k : ℝ) + 1)) := by
  let f (n : ℕ) := 1 / ((n : ℝ) + 1 + k)
  have eq : ∀ n : ℕ, 1 / ((n : ℝ) + 1 + k) -
      1 / ((n : ℝ) + 1 + (k+1 : ℕ)) = f n - f (n+1) := by
    intro n
    dsimp [f]
    push_cast
    ring
  simp_rw [eq]
  have hs : ∀ N, (∑ n ∈ Finset.range N, (f n - f (n+1))) = f 0 - f N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hn : ∀ n, 0 ≤ f n - f (n+1) := by
    intro n
    apply sub_nonneg.mpr
    dsimp [f]
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  have ha := summable_of_sum_range_le (c := f 0) hn (fun n => by
    rw [hs n]
    exact sub_le_self _ (by dsimp [f]; positivity))
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1 + k) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (fun n => by dsimp; linarith [Nat.cast_nonneg (α := ℝ) k])
      tendsto_natCast_atTop_atTop
  have hz : Tendsto f atTop (𝓝 0) := by
    simpa only [f, one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  have lim : Tendsto (fun N => ∑ n ∈ Finset.range N, (f n - f (n+1))) atTop
      (𝓝 (1 / ((k : ℝ) + 1))) := by
    simp_rw [hs]
    have h0 : f 0 = 1 / ((k : ℝ)+1) := by simp [f, add_comm]
    have hc : Tendsto (fun _ : ℕ => f 0) atTop (𝓝 (f 0)) := tendsto_const_nhds
    simpa only [sub_zero, h0] using hc.sub hz
  have e := tendsto_nhds_unique ha.hasSum.tendsto_sum_nat lim
  rw [← e]
  exact ha.hasSum

theorem harmonic_nat (k : ℕ) : harmonicC (k : ℂ) = ((harmonic k : ℚ) : ℂ) := by
  have h : HasSum (fun n : ℕ =>
      1 / ((n : ℝ)+1) - 1 / ((n : ℝ)+1+k)) (harmonic k : ℝ) := by
    induction k with
    | zero =>
      have hz : harmonic 0 = 0 := by
        unfold harmonic
        rw [Finset.Icc_eq_empty (by decide : ¬ (1 : ℕ) ≤ 0), Finset.sum_empty]
      simp [hz]
    | succ k ih =>
      have e := ih.add (reciprocal_hasSum k)
      rw [harmonic_add_one, Rat.cast_add, add_comm]
      push_cast
      convert e using 1
      · funext n
        push_cast
        ring
      · push_cast
        ring
  have hh := (Complex.hasSum_ofReal.mpr h).tsum_eq
  unfold harmonicC
  push_cast at hh
  exact hh

def seriesTerm (L : Input) (i n : ℕ) : ℝ := L.a n / (n : ℝ)^(6+i)

private theorem series_eq (L : Input) (i : ℕ) :
    axis L (6 + i) =
      (L.code.bias : ℝ) * (harmonic (6+i) : ℝ) + (L.code.pole : ℝ) / (5+i) -
      ∑' n : ℕ, seriesTerm L i (n+2) := by
  have expTerm (n : ℕ) :
      (L.a (n+2) : ℂ) *
        Complex.exp (-(((6 : ℝ)+i : ℝ) : ℂ) * (Real.log ((n : ℝ)+2) : ℂ)) =
        (seriesTerm L i (n+2) : ℂ) := by
    have hp : 0 < (n : ℝ) + 2 := by positivity
    have e : Real.exp (-((6 : ℝ)+i) * Real.log ((n : ℝ)+2)) =
        1 / ((n : ℝ)+2)^(6+i) := by
      rw [neg_mul, Real.exp_neg, one_div]
      have hcast : (6 : ℝ)+i = ((6+i : ℕ) : ℝ) := by push_cast <;> rfl
      rw [hcast, Real.exp_nat_mul, Real.exp_log hp]
    have ec := congrArg Complex.ofReal e
    simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow] at ec
    unfold seriesTerm
    push_cast at ec ⊢
    rw [ec]
    ring
  unfold axis signal
  have eh : harmonicC (((6 : ℝ)+i : ℝ) : ℂ) =
      ((harmonic (6+i) : ℚ) : ℂ) := by
    simpa using harmonic_nat (6+i)
  rw [eh]
  have hh : (∑' n : ℕ, (L.a (n+2) : ℂ) *
        Complex.exp (-(((6 : ℝ)+i : ℝ) : ℂ) * (Real.log ((n : ℝ)+2) : ℂ))) =
      ((∑' n : ℕ, seriesTerm L i (n+2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr expTerm
  rw [hh]
  have hd : (((6 : ℝ)+i : ℝ) : ℂ) - 1 = ((5 + (i : ℝ) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hd]
  have hreal :
      (L.code.bias : ℂ) * (harmonic (6+i) : ℂ) +
        (L.code.pole : ℂ) / ((5 + (i : ℝ) : ℝ) : ℂ) -
        ((∑' n : ℕ, seriesTerm L i (n+2) : ℝ) : ℂ) =
      (((L.code.bias : ℝ) * (harmonic (6+i) : ℝ) +
        (L.code.pole : ℝ) / (5+(i : ℝ)) -
        (∑' n : ℕ, seriesTerm L i (n+2)) : ℝ) : ℂ) := by push_cast <;> rfl
  rw [hreal, Complex.ofReal_re]


private theorem addIcc {k : ℕ} (hk : 1 ≤ k) :
    Finset.Icc 2 (k+1) = insert (k+1) (Finset.Icc 2 k) := by
  ext t
  simp only [Finset.mem_insert, Finset.mem_Icc]
  omega

private theorem series_step (L : Input) (i k : ℕ) (hk : 1 ≤ k) :
    |seriesTerm L i (k+1)| ≤
      ((L.d : ℝ) / 4 / 2^i) * (1 / (k : ℝ)^4 - 1 / ((k : ℝ)+1)^4) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  have ht : 4 / ((k : ℝ)+1)^5 ≤ 1 / (k : ℝ)^4 - 1 / ((k : ℝ)+1)^4 := by
    field_simp
    <;> nlinarith [show 0 ≤ (k : ℝ)^2 by positivity, show 0 ≤ (k : ℝ)^3 by positivity]
  have hg := L.growth (k+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hg
  unfold seriesTerm
  rw [abs_div, Nat.cast_add, Nat.cast_one, abs_of_pos (by positivity : 0 < ((k : ℝ)+1)^(6+i)),
    pow_add]
  calc
    _ ≤ (L.d : ℝ) * ((k : ℝ)+1) / (((k : ℝ)+1)^6 * 2^i) :=
      div_le_div₀ (by positivity) hg (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) i) (by positivity))
    _ = ((L.d : ℝ) / 4 / 2^i) * (4 / ((k : ℝ)+1)^5) := by field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

private def partialR (L : Input) (i k : ℕ) : ℝ :=
  ∑ r ∈ Finset.Icc 2 k, seriesTerm L i r

private theorem partial_step (L : Input) (i k : ℕ) (hk : 1 ≤ k) :
    partialR L i (k+1) = seriesTerm L i (k+1) + partialR L i k := by
  unfold partialR
  rw [addIcc hk, Finset.sum_insert (by simp)]

private theorem series_tail (L : Input) (M i : ℕ) (hM : 1 ≤ M) :
    |(∑' n : ℕ, seriesTerm L i (n+2)) - partialR L i M| ≤
      ((L.d : ℝ) / 4 / 2^i) * (1 / (M : ℝ)^4) := by
  let c : ℝ := (L.d : ℝ) / 4 / 2^i
  have hc : 0 ≤ c := by unfold c; positivity
  have ha : Summable (fun n : ℕ => seriesTerm L i (n+2)) := by
    apply Summable.of_norm
    apply summable_of_sum_range_le (c := c) (fun n => norm_nonneg _)
    intro k
    have hu : (∑ n ∈ Finset.range k, ‖seriesTerm L i (n+2)‖) ≤
        c * (1 - 1 / ((k : ℝ)+1)^4) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Real.norm_eq_abs, Nat.cast_succ]
        have ht := series_step L i (k+1) (by omega)
        rw [Nat.cast_succ] at ht
        change |seriesTerm L i (k+2)| ≤ c * _ at ht
        linarith only [ih, ht]
    exact hu.trans (mul_le_of_le_one_right hc (sub_le_self _ (by positivity)))
  have eq (n : ℕ) : (∑ k ∈ Finset.range n, seriesTerm L i (k+2)) =
      partialR L i (n+1) := by
    induction n with
    | zero =>
      unfold partialR
      rw [Finset.Icc_eq_empty (by decide : ¬ (2 : ℕ) ≤ 0+1)]
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, partial_step L i (n+1) (by omega), add_comm]
  have ht := ha.hasSum.tendsto_sum_nat
  simp_rw [eq] at ht
  have hpart (k : ℕ) (hk : M ≤ k) :
      |partialR L i k - partialR L i M| ≤ c * (1 / (M : ℝ)^4 - 1 / (k : ℝ)^4) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hmk ih =>
      rw [partial_step L i k (by omega), add_sub_assoc, Nat.cast_succ]
      refine (abs_add_le _ _).trans ?_
      have hs := series_step L i k (by omega)
      change |seriesTerm L i (k+1)| ≤ c * _ at hs
      linarith only [ih, hs]
  have hcst : Tendsto (fun _ : ℕ => partialR L i M) atTop (𝓝 (partialR L i M)) :=
    tendsto_const_nhds
  apply le_of_tendsto ((ht.sub hcst).abs)
  filter_upwards [eventually_ge_atTop M] with n hn
  exact (hpart (n+1) (by omega)).trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hc)

private theorem sixth_mass (M : ℕ) :
    (∑ r ∈ Finset.Icc 2 M, 1 / (r : ℝ)^6) ≤ 7/320 := by
  by_cases h : 2 ≤ M
  · have aux : (∑ r ∈ Finset.Icc 2 M, 1 / (r : ℝ)^6) + 1 / (5 * (M : ℝ)^5) ≤
        7/320 := by
      induction M, h using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
        have ht : 1 / ((k : ℝ)+1)^6 + 1 / (5 * ((k : ℝ)+1)^5) ≤ 1 / (5 * (k : ℝ)^5) := by
          field_simp
          <;> nlinarith [show 0 ≤ (k : ℝ)^2 by positivity, show 0 ≤ (k : ℝ)^3 by positivity,
            show 0 ≤ (k : ℝ)^4 by positivity]
        rw [addIcc (show 1 ≤ k by omega), Finset.sum_insert (by simp), Nat.cast_succ]
        linarith only [ih, ht]
    exact le_trans (le_add_of_nonneg_right (by positivity)) aux
  · rw [Finset.Icc_eq_empty h, Finset.sum_empty]
    norm_num


private theorem digits_error (L : Input) (M i : ℕ) :
    |(partialQ L.code M i M : ℝ) - partialR L i M| ≤
      (1 / (M : ℝ)^4 / 2^i) * (7/320) := by
  unfold partialQ partialR seriesTerm
  simp only [Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ r ∈ Finset.Icc 2 M, (1 / (M : ℝ)^4 / 2^i) * (1 / (r : ℝ)^6) := by
      refine Finset.sum_le_sum fun r hr => ?_
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hr
      have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hl
      have hrp : (0 : ℝ) < r := by linarith
      have h := digit_close L M r hl hu
      unfold err at h
      push_cast at h
      rw [← sub_div, abs_div, abs_of_pos (pow_pos hrp _), pow_add]
      refine (div_le_div₀ (by positivity : 0 ≤ 1 / (M : ℝ)^4) h
        (by positivity : 0 < (r : ℝ)^6 * 2^i)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hr' i)
          (by positivity))).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sixth_mass M) (by positivity)

theorem raw_error (L : Input) (M i : ℕ) (hM : 1 ≤ M) :
    |(rawSample L.code M i : ℝ) - axis L (6+i)| ≤
      ((7:ℝ)/320 + L.d/4) / (M:ℝ)^4 / 2^i := by
  rw [series_eq]
  unfold rawSample
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_ofNat]
  rw [sub_sub_sub_cancel_left]
  refine (abs_sub_le _ (partialR L i M) _).trans ?_
  rw [abs_sub_comm (partialR L i M)]
  refine (add_le_add (series_tail L M i hM) (digits_error L M i)).trans ?_
  exact le_of_eq (by ring)


theorem approx_raw (L : Input) (m i : ℕ) :
    approxValue L m i = rawSample L.code (prefixSize L m) i := by
  simp only [approxValue, rawSample, partialQ, digitQ, div_mul_eq_div_div]

theorem prefix_error (L : Input) (m : ℕ) (he : eligible L m) (i : ℕ) :
    |(approxValue L m i : ℝ) - axis L (6+i)| ≤
      (87 : ℝ) / (320 * (m : ℝ)^2) / 2^i := by
  have hm : 2 ≤ m := (max_le_iff.mp he).1
  have hp := prefixSize_bound L m
  have hd := L.pos
  have hmp : 0 < m := by omega
  have hdp : 0 < L.d := by omega
  have hH : 0 < prefixSize L m := by
    have hc : 0 < (prefixSize L m)^4 := lt_of_lt_of_le (by positivity) hp
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hc
    norm_num at hc
  have hp' : (L.d : ℝ) * (m : ℝ)^2 ≤ (prefixSize L m : ℝ)^4 := by exact_mod_cast hp
  have hd' : (1 : ℝ) ≤ L.d := by exact_mod_cast hd
  rw [approx_raw]
  refine (raw_error L _ i hH).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hp', mul_le_mul_of_nonneg_right hd' (sq_nonneg (m : ℝ))]

end URHConditional.RRHerglotzFrontier
end
