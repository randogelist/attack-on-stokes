import QQRH_PartB.Spine.Enclosure

/-!
The exponential interval for nonnegative arguments. The first omitted
term controls the tail, even along a convergent sequence of arguments.
-/

namespace QQRHPrimeRootArithmetic.PartB.Enclosure

open Filter
open scoped Topology

noncomputable section

private theorem exp_series (r : ℝ) :
    HasSum (fun i : ℕ => r ^ i / (Nat.factorial i : ℝ)) (Real.exp r) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp r

private theorem exp_upper (l : ℕ) (r : ℝ) (hr : 0 ≤ r) (hl : r < (l : ℝ) + 1) :
    Real.exp r ≤ (∑ i ∈ Finset.range l, r ^ i / (Nat.factorial i : ℝ)) +
      (r ^ l / (Nat.factorial l : ℝ)) / (1 - r / ((l : ℝ) + 1)) := by
  let f : ℕ → ℝ := fun i => r ^ i / (Nat.factorial i : ℝ)
  let q := r / ((l : ℝ) + 1)
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := (div_lt_one (by positivity : 0 < (l : ℝ) + 1)).mpr hl
  have step (n : ℕ) : f (n + 1) = f n * (r / ((n : ℝ) + 1)) := by
    simp only [f, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, Nat.cast_succ, div_mul_div_comm]
    rw [mul_comm ((n : ℝ) + 1)]
  have major (i : ℕ) : f (i + l) ≤ f l * q ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.succ_add]
      change f ((i + l) + 1) ≤ f l * q ^ (i + 1)
      rw [step, pow_succ, ← mul_assoc]
      have hratio : r / (((i + l : ℕ) : ℝ) + 1) ≤ q := by
        apply div_le_div_of_nonneg_left hr (show 0 < (l : ℝ) + 1 by positivity)
        rw [Nat.cast_add]
        have hnn : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
        linarith
      have hf : 0 ≤ f l := by unfold f; positivity
      exact mul_le_mul ih hratio (by positivity) (mul_nonneg hf (pow_nonneg hq i))
  have hs : HasSum (fun i => f (i + l)) (Real.exp r - ∑ i ∈ Finset.range l, f i) :=
    (hasSum_nat_add_iff' (f := f) l).mpr (exp_series r)
  have ht := hasSum_le major hs ((hasSum_geometric_of_lt_one hq hq').mul_left (f l))
  change Real.exp r ≤ (∑ i ∈ Finset.range l, f i) + f l / (1 - q)
  rw [add_comm, ← sub_le_iff_le_add, div_eq_mul_inv]
  exact ht

theorem expNonneg_sound (l : ℕ) (hl : 0 < l) (x : ℚ) (hx : 0 ≤ x)
    (a : Bounds) (ha : expNonneg l x = some a) : Encloses a (Real.exp (x : ℝ)) := by
  clear hl
  unfold expNonneg at ha
  split at ha
  · rename_i h
    have he := Option.some.inj ha
    subst a
    have hx' : 0 ≤ (x : ℝ) := by exact_mod_cast hx
    have h' : (x : ℝ) < (l : ℝ) + 1 := by exact_mod_cast h
    dsimp only [Encloses]
    push_cast
    exact ⟨Real.sum_le_exp_of_nonneg hx' l, exp_upper l _ hx' h'⟩
  · cases ha

theorem expNonneg_limit (x : ℕ → ℚ) (z : ℝ) (hx : ∀ l, 0 ≤ x l)
    (ht : Tendsto (fun l => (x l : ℝ)) atTop (𝓝 z)) :
    ∃ a : ℕ → Bounds, (∀ᶠ l in atTop, expNonneg l (x l) = some (a l)) ∧
      Tendsto (fun l => ((a l).lo : ℝ)) atTop (𝓝 (Real.exp z)) ∧
      Tendsto (fun l => ((a l).hi : ℝ)) atTop (𝓝 (Real.exp z)) := by
  let a : ℕ → Bounds := fun l =>
    let v := ∑ i ∈ Finset.range l, (x l) ^ i / (Nat.factorial i : ℚ)
    let w := ((x l) ^ l / (Nat.factorial l : ℚ)) / (1 - x l / ((l : ℚ) + 1))
    ⟨v, v + w⟩
  have hratio : Tendsto (fun l => (x l : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [← div_eq_mul_one_div, mul_zero] using
      ht.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hvalid : ∀ᶠ l in atTop, expNonneg l (x l) = some (a l) := by
    filter_upwards [hratio.eventually (gt_mem_nhds zero_lt_one)] with l hl
    have hl' : (x l : ℝ) < (l : ℝ) + 1 :=
      (div_lt_one (by positivity : 0 < (l : ℝ) + 1)).mp hl
    have hq : x l < (l : ℚ) + 1 := by exact_mod_cast hl'
    simp only [expNonneg, if_pos hq, a]
  have hx' (l : ℕ) : 0 ≤ (x l : ℝ) := by exact_mod_cast hx l
  have hnum : Tendsto (fun l => (x l : ℝ) ^ l / (Nat.factorial l : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (exp_series (z + 1)).summable.tendsto_atTop_zero ?_ ?_
    · filter_upwards with l
      exact div_nonneg (pow_nonneg (hx' l) l) (Nat.cast_nonneg _)
    · filter_upwards [ht.eventually (gt_mem_nhds (show z < z + 1 by linarith))] with l hl
      have hxl : (x l : ℝ) < z + 1 := hl
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hx' l) hxl.le l) (Nat.cast_nonneg _)
  have hden : Tendsto (fun l => 1 - (x l : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  have hwidth : Tendsto (fun l => ((a l).hi : ℝ) - ((a l).lo : ℝ)) atTop (𝓝 0) := by
    have heq : (fun l => ((a l).hi : ℝ) - ((a l).lo : ℝ)) =
        (fun l => ((x l : ℝ) ^ l / (Nat.factorial l : ℝ)) /
          (1 - (x l : ℝ) / ((l : ℝ) + 1))) := by
      funext l
      dsimp only [a]
      push_cast
      ring
    rw [heq]
    have hdiv := hnum.div hden one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv
  have henc : ∀ᶠ l in atTop, Encloses (a l) (Real.exp (x l : ℝ)) := by
    filter_upwards [hvalid, eventually_gt_atTop 0] with l ha hl
    exact expNonneg_sound l hl (x l) (hx l) (a l) ha
  have hleft : Tendsto
      (fun l => Real.exp (x l : ℝ) - (((a l).hi : ℝ) - ((a l).lo : ℝ)))
      atTop (𝓝 (Real.exp z)) := by
    simpa only [sub_zero] using ht.rexp.sub hwidth
  have hlo : Tendsto (fun l => ((a l).lo : ℝ)) atTop (𝓝 (Real.exp z)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hleft ht.rexp ?_ ?_
    · filter_upwards [henc] with l hl
      linarith [hl.2]
    · filter_upwards [henc] with l hl
      exact hl.1
  refine ⟨a, hvalid, hlo, ?_⟩
  simpa only [sub_add_cancel, zero_add] using hwidth.add hlo

end

end QQRHPrimeRootArithmetic.PartB.Enclosure
