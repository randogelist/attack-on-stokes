import FRONTIER10C.Spine.Tails
import FRONTIER10C.Spine.Truncation

/-!
The smallness implication of E08. For any fixed C, weighting the remainder
at depth n by exp(C Bₙ) still gives a null sequence. A slightly larger
geometric base absorbs the weight in every term from depth n onwards.
The polynomial estimate then follows by induction, including mixed points.
-/

set_option autoImplicit false
open Filter Topology

namespace FRONTIER10C
noncomputable section

namespace Gap

theorem prefix_add_tail (t : Point) (i : Coord) {n : ℕ} (hn : 1 ≤ n) :
    prefixValue n t.val i + tail t.val i n = value t.val i := by
  have hs := tails_shift_summable t.val t.property.1 t.property.2.1 i 1
  symm
  unfold value tail prefixValue
  rw [← hs.sum_add_tsum_nat_add (n-1)]
  refine congrArg₂ (fun x y : ℝ => x + y) ?_ ?_
  · refine Finset.sum_congr rfl ?_
    intro d _
    exact congrArg (scale t.val i) (Nat.add_comm 1 d)
  · refine tsum_congr ?_
    intro l
    exact congrArg (scale t.val i) (show 1 + (l + (n-1)) = n + l by omega)

theorem tail_tends (q : ℝ) (i : Coord) :
    Tendsto (fun n => tail q i n) atTop (𝓝 0) := by
  refine (tendsto_sum_nat_add (scale q i)).congr' (Eventually.of_forall ?_)
  intro n
  exact tsum_congr fun l => congrArg (scale q i) (Nat.add_comm l n)

def weight (C : ℝ) (n : ℕ) : ℝ :=
  Real.exp (C * (Nat.factorial (2 ^ n - 1) : ℝ))

theorem weight_pos (C : ℝ) (n : ℕ) : 0 < weight C n := Real.exp_pos _

/-- All future markers are at least 2^n times the previous factorial bound. -/
theorem weight_le (C δ : ℝ) (hδ : 0 < δ) (w : Path) :
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, weight C n ≤ Real.exp δ ^ marker w (n+l) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (C / δ)
  have hc : C ≤ (k : ℝ) * δ := ((div_lt_iff₀ hδ).mp hk).le
  have hd (m : ℕ) : m < (2 : ℕ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; omega
  filter_upwards [eventually_ge_atTop k] with n hn
  intro l
  have hm : k * Nat.factorial (2 ^ n - 1) ≤ marker w (n+l) := by
    calc
      _ ≤ cutoff n := (degree_below_cutoff (lt_of_le_of_lt hn (hd n))).le
      _ ≤ marker w n := (marker_bounds w n).1
      _ ≤ marker w (n+l) := (marker_strict w).monotone (Nat.le_add_right n l)
  unfold weight
  rw [← Real.exp_nat_mul]
  apply Real.exp_monotone
  calc
    _ ≤ (k : ℝ) * δ * (Nat.factorial (2 ^ n - 1) : ℝ) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ((k * Nat.factorial (2 ^ n - 1) : ℕ) : ℝ) * δ := by
      rw [Nat.cast_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hδ.le

/-- Compare the entire weighted tail to the tail at exp(δ) t, where
δ = -log(t)/2, so the new geometric base remains strictly below one. -/
theorem weighted_tail (C : ℝ) (t : Point) (i : Coord) :
    Tendsto (fun n => weight C n * tail t.val i n) atTop (𝓝 0) := by
  have ht := t.property.1
  have hu := t.property.2.1
  let δ := -Real.log t.val / 2
  have hl := Real.log_neg ht hu
  have hδ : 0 < δ := half_pos (neg_pos.mpr hl)
  let q := Real.exp δ * t.val
  have hq : 0 < q := mul_pos (Real.exp_pos _) ht
  have hq1 : q < 1 := by
    calc
      q = Real.exp (δ + Real.log t.val) := by rw [Real.exp_add, Real.exp_log ht]
      _ < 1 := Real.exp_lt_one_iff.mpr (by unfold δ; linarith)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tail_tends q i) ?_ ?_
  · filter_upwards with n
    exact (mul_pos (weight_pos C n) (tails_pos t.val ht hu i n)).le
  · filter_upwards [weight_le C δ hδ i.1] with n hn
    have hs := tails_shift_summable t.val ht hu i n
    have hqsum := tails_shift_summable q hq hq1 i n
    unfold tail
    rw [← hs.tsum_mul_left (weight C n)]
    refine Summable.tsum_le_tsum ?_ (hs.mul_left (weight C n)) hqsum
    intro l
    calc
      _ ≤ Real.exp δ ^ marker i.1 (n+l) * scale t.val i (n+l) :=
        mul_le_mul_of_nonneg_right (hn l) (tails_scale_pos t.val ht i (n+l)).le
      _ = scale q i (n+l) := by
        unfold scale q
        rw [mul_pow]
        ring

end Gap

theorem prefix_tends (t : Point) (i : Coord) :
    Tendsto (fun n => prefixValue n t.val i) atTop (𝓝 (value t.val i)) := by
  have hv : Tendsto (fun _ : ℕ => value t.val i) atTop (𝓝 (value t.val i)) :=
    tendsto_const_nhds
  have h := hv.sub (Gap.tail_tends t.val i)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact sub_eq_iff_eq_add.mpr (Gap.prefix_add_tail t i hn).symm

namespace Gap

theorem weighted_error (C : ℝ) (t : Point) (i : Coord) :
    Tendsto (fun n => weight C n * (value t.val i - prefixValue n t.val i))
      atTop (𝓝 0) := by
  refine (weighted_tail C t i).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he : value t.val i - prefixValue n t.val i = tail t.val i n := by
    rw [← prefix_add_tail t i hn, add_sub_cancel_left]
  exact congrArg (fun z : ℝ => weight C n * z) he.symm

/-- At each multiplication, put the weight on the difference factor only. -/
theorem weighted_polynomial (C : ℝ) (s : ℕ) (P : MvPolynomial (Fin s) ℚ)
    (u : Fin s → Coord) (t : Fin s → Point) :
    Tendsto (fun n => weight C n *
      (MvPolynomial.aeval (fun i => value (t i).val (u i)) P -
        MvPolynomial.aeval (fun i => prefixValue n (t i).val (u i)) P))
      atTop (𝓝 0) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C, sub_self, mul_zero]
    exact tendsto_const_nhds
  | add p q hp hq =>
    have h := hp.add hq
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall ?_)
    intro n
    simp only [map_add]
    ring
  | mul_X p i hp =>
    have h₁ := hp.mul (prefix_tends (t i) (u i))
    have h₂ := (weighted_error C (t i) (u i)).const_mul
      (MvPolynomial.aeval (fun j => value (t j).val (u j)) p)
    have h := h₁.add h₂
    rw [zero_mul, mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall ?_)
    intro n
    simp only [map_mul, MvPolynomial.aeval_X]
    ring

end Gap

/-- A relation at the limits forces an exact relation at every sufficiently
late synchronized prefix. The sole arithmetic input is the lower bound. -/
theorem gap_vanish (hb : PrefixLowerBound) (s : ℕ) (P : MvPolynomial (Fin s) ℚ)
    (u : Fin s → Coord) (t : Fin s → Point)
    (h : MvPolynomial.aeval (fun i => value (t i).val (u i)) P = 0) :
    ∀ᶠ n in atTop, MvPolynomial.aeval (fun i => prefixValue n (t i).val (u i)) P = 0 := by
  obtain ⟨C, _, hc⟩ := hb s P u t
  have hs := (Gap.weighted_polynomial C s P u t).abs
  rw [abs_zero] at hs
  filter_upwards [hs.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with n hn hn1
  by_contra hne
  have hl : Real.exp (-C * (Nat.factorial (2 ^ n - 1) : ℝ)) ≤
      |MvPolynomial.aeval (fun i => prefixValue n (t i).val (u i)) P| := hc n hn1 hne
  change |Gap.weight C n *
    (MvPolynomial.aeval (fun i => value (t i).val (u i)) P -
      MvPolynomial.aeval (fun i => prefixValue n (t i).val (u i)) P)| < 1 at hn
  rw [h, zero_sub, abs_mul, abs_neg, abs_of_pos (Gap.weight_pos C n)] at hn
  apply (not_lt_of_ge hl)
  rw [neg_mul, Real.exp_neg, ← one_div]
  apply (lt_div_iff₀ (Real.exp_pos _)).mpr
  rw [mul_comm]
  exact hn

end
end FRONTIER10C
