import FRONTIER10C.Spine.Gap

/-!
Uniform factorial tails and finite covers of a full family of jets.
At depth d the same bound works for every path. The factor L^(A^d)
can be chosen independently of the input, order and path.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FRONTIER10C.DTA
noncomputable section
open Filter Topology

/-- Sum over every integer exponent above the common factorial cutoff,
after absorbing a weight W by enlarging the geometric base to q. -/
theorem jet_factorial_tail (t : Point) (j d : ℕ) (w : Path)
    (q : ℝ) (htq : t.val ≤ q) (hq : q < 1)
    (W : ℝ) (hW : W ≤ (q / t.val) ^ cutoff d) :
    W * tail t.val (w, j) d ≤
      ∑' k : ℕ, ((k + cutoff d : ℕ) : ℝ) ^ j * q ^ (k + cutoff d) := by
  have ht := t.property.1
  have hq0 := ht.trans_le htq
  have hb : 1 ≤ q / t.val := (one_le_div₀ ht).mpr htq
  have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq0]
  let F (k : ℕ) : ℝ := (k : ℝ) ^ j * q ^ k
  have hs : Summable F := summable_pow_mul_geometric_of_norm_lt_one j hn
  have hg : Summable (fun k : ℕ => F (k + cutoff d)) :=
    (summable_nat_add_iff (cutoff d)).2 hs
  let e (l : ℕ) := marker w (d + l) - cutoff d
  have hm (l : ℕ) : cutoff d ≤ marker w (d + l) :=
    (marker_bounds w d).1.trans ((marker_strict w).monotone (Nat.le_add_right d l))
  have heq (l : ℕ) : e l + cutoff d = marker w (d + l) :=
    Nat.sub_add_cancel (hm l)
  have he : Function.Injective e := by
    intro l r hlr
    have h : marker w (d + l) = marker w (d + r) := by
      rw [← heq l, ← heq r, hlr]
    exact Nat.add_left_cancel ((marker_strict w).injective h)
  have hf := tails_shift_summable t.val ht t.property.2.1 (w, j) d
  change W * tail t.val (w, j) d ≤ ∑' k : ℕ, F (k + cutoff d)
  unfold tail
  rw [← hf.tsum_mul_left W]
  refine Summable.tsum_le_tsum_of_inj e he ?_ ?_ (hf.mul_left W) hg
  · intro k _
    unfold F
    positivity
  · intro l
    calc
      _ ≤ (q / t.val) ^ marker w (d + l) * scale t.val (w, j) (d + l) :=
        mul_le_mul_of_nonneg_right (hW.trans (pow_le_pow_right₀ hb (hm l)))
          (tails_scale_pos t.val ht (w, j) (d + l)).le
      _ = F (e l + cutoff d) := by
        rw [heq]
        change (q / t.val) ^ marker w (d + l) *
            ((marker w (d + l) : ℝ) ^ j * t.val ^ marker w (d + l)) =
          (marker w (d + l) : ℝ) ^ j * q ^ marker w (d + l)
        rw [mul_left_comm, ← mul_pow, div_mul_cancel₀ _ ht.ne']

private theorem jet_pow_bound (A d : ℕ) : A ^ d ≤ Nat.factorial (A + d) := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact Nat.factorial_pos _
  | succ d ih =>
    change A ^ (d + 1) ≤ Nat.factorial ((A + d) + 1)
    rw [pow_succ, Nat.factorial_succ, Nat.mul_comm (A ^ d) A]
    exact Nat.mul_le_mul (by omega) ih

private theorem jet_twice_depth (d : ℕ) : d + d ≤ (2 : ℕ) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    cases d with
    | zero => norm_num
    | succ d => omega

theorem jet_cutoff_dominates (k A : ℕ) :
    ∀ᶠ d : ℕ in atTop, k * A ^ d ≤ cutoff d := by
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (A + 1)] with d hk hA
  have h := jet_twice_depth d
  rw [cutoff_factor]
  exact Nat.mul_le_mul (by omega) ((jet_pow_bound A d).trans (Nat.factorial_le (by omega)))

/-- The order of quantifiers is uniform in the path. -/
theorem jet_tail_uniform (t : Point) (j A : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ∀ᶠ d : ℕ in atTop, ∀ w : Path, L ^ (A ^ d) * tail t.val (w, j) d ≤ 1 := by
  obtain ⟨q, htq, hq⟩ := exists_between t.property.2.1
  have hb : 1 < q / t.val := (one_lt_div₀ t.property.1).mpr htq
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt L hb
  let F (n : ℕ) : ℝ := (n : ℝ) ^ j * q ^ n
  have hlim : Tendsto (fun d : ℕ => ∑' l : ℕ, F (l + cutoff d)) atTop (𝓝 0) :=
    (tendsto_sum_nat_add F).comp cutoff_strict.tendsto_atTop
  filter_upwards [jet_cutoff_dominates k A, hlim.eventually (gt_mem_nhds zero_lt_one)]
    with d hd hd'
  intro w
  have hw : L ^ (A ^ d) ≤ (q / t.val) ^ cutoff d := by
    calc
      _ ≤ ((q / t.val) ^ k) ^ (A ^ d) :=
        pow_le_pow_left₀ (zero_le_one.trans hL) hk.le _
      _ ≤ _ := by
        rw [← pow_mul]
        exact pow_le_pow_right₀ hb.le hd
  exact (jet_factorial_tail t j d w q htq.le hq _ hw).trans (le_of_lt hd')

private def jet_pad {d : ℕ} (u : Fin d → Bool) : Path :=
  fun n => if h : n < d then u ⟨n, h⟩ else false

private theorem jet_pad_prefix (t : Point) (j d : ℕ) (w : Path) :
    prefixValue d t.val (jet_pad (fun i : Fin d => w i.val), j) =
      prefixValue d t.val (w, j) := by
  let v : Path := jet_pad (fun i : Fin d => w i.val)
  have hk (n : ℕ) (hn : n ≤ d) : key v n = key w n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : v n = w n := by simp [v, jet_pad, show n < d from hn]
      rw [key, key, ih (by omega), he]
  change prefixValue d t.val (v, j) = _
  unfold prefixValue
  refine Finset.sum_congr rfl ?_
  intro n hn
  have h := Finset.mem_range.mp hn
  simp only [scale, marker, hk (n + 1) (by omega)]

/-- At most 2^d centers cover every path at the indicated precision. -/
theorem jet_net (t : Point) (j A : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    ∀ᶠ d : ℕ in atTop, ∃ u : Fin (2 ^ d) → ℝ, ∀ w : Path, ∃ i,
      L ^ (A ^ d) * |value t.val (w, j) - u i| ≤ 1 := by
  classical
  filter_upwards [jet_tail_uniform t j A L hL, eventually_ge_atTop 1] with d hd hd1
  let e : (Fin d → Bool) ≃ Fin (2 ^ d) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])
  refine ⟨fun i => prefixValue d t.val (jet_pad (e.symm i), j), fun w => ?_⟩
  refine ⟨e (fun i => w i.val), ?_⟩
  dsimp only
  rw [e.symm_apply_apply, jet_pad_prefix, ← Gap.prefix_add_tail t (w, j) hd1,
    add_sub_cancel_left, abs_of_pos (tails_pos t.val t.property.1 t.property.2.1 (w, j) d)]
  exact hd w

end
end FRONTIER10C.DTA
