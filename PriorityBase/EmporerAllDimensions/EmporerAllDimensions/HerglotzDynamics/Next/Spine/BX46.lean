import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX45

/-! BX46. The row estimates use the same pairing and block projections as BX36.
The weighted argument takes per-block Fourier comparison as input. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next
open Filter Topology
open scoped Classical

theorem successor_iterate (k j t : ℕ) :
    successorIndex^[t] (Nat.pair k j) = Nat.pair (k+t) j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [successorIndex, Nat.add_assoc]

/-- These columns witness the smallest possible increase of rank. -/
theorem slow_columns (j t : ℕ) (hj : t < j) :
    successorIndex^[t] (Nat.pair 0 j) = j*j + t := by
  rw [successor_iterate, zero_add]
  simp [Nat.pair, hj]

theorem successor_growth (n t : ℕ) : n + t ≤ successorIndex^[t] n := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    have step (i : ℕ) : i < successorIndex i := by
      have h := Nat.pair_lt_pair_left (Nat.unpair i).2 (Nat.lt_succ_self (Nat.unpair i).1)
      rw [Nat.pair_unpair] at h
      exact h
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (step _))

/-- The extra shell displacement is at most a 2^(-t) fraction of l+1. -/
theorem shell_displacement (n t l : ℕ) (hl : 2 ^ (successorIndex^[t] n) ≤ l+1) :
    2^n * 2^t ≤ l+1 := by
  rw [← pow_add]
  exact (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (successor_growth n t)).trans hl

def reverseOrder (s : ℝ) (t : ℕ) : ℝ := s * (1 + 1 / (2 : ℝ)^t)

theorem reverseOrder_le (s : ℝ) (hs : 0 ≤ s) (t : ℕ) (ht : 1 ≤ t) :
    reverseOrder s t ≤ 3*s/2 := by
  have hp : (2 : ℝ) ≤ (2 : ℝ)^t := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ht
  have hd : 1 / (2 : ℝ)^t ≤ 1/2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  unfold reverseOrder
  nlinarith [mul_le_mul_of_nonneg_left hd hs]

/-- The masked series goes to zero for every summable nonnegative sequence. -/
theorem row_tail (d : ℕ → ℝ) (hd : Summable d) (hn : ∀ n, 0 ≤ d n) :
    Tendsto (fun t => ∑' n, if rowMask t n then d n else 0) atTop (𝓝 0) := by
  let a (t n : ℕ) := if rowMask t n then d n else 0
  have ha (n : ℕ) : Tendsto (fun t => a t n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (Nat.unpair n).1] with t ht
    simp [a, rowMask, not_le.mpr ht]
  have hb : ∀ᶠ t in atTop, ∀ n, ‖a t n‖ ≤ d n := by
    filter_upwards with t n
    unfold a
    split
    · exact le_of_eq (by rw [Real.norm_eq_abs, abs_of_nonneg (hn n)])
    · simpa using hn n
  simpa only [a, tsum_zero] using
    tendsto_tsum_of_dominated_convergence (f := a) (g := fun _ => 0) hd ha hb

/-- (104) in squared norms. The output energies e are indexed by their
input blocks. The comparison hcell is the integrated fibre estimate. -/
theorem reverse_estimate (s C : ℝ) (t : ℕ) (e : ℕ → ℝ) (d : ℝ → ℕ → ℝ)
    (Y D : ℝ) (he : HasSum e (Y^2))
    (hd : HasSum (fun n => if rowMask t n then d (reverseOrder s t) n else 0) (D^2))
    (hcell : ∀ n, e n ≤ C^2 * (if rowMask t n then d (reverseOrder s t) n else 0)) :
    Y^2 ≤ (C*D)^2 := by
  rw [mul_pow]
  have h := hd.mul_left (C^2)
  rw [← he.tsum_eq, ← h.tsum_eq]
  exact he.summable.tsum_le_tsum hcell h.summable

/-- Power comparison for the sharpness argument. On the torus the geometric
input is the family of unit vectors obtained by annihilating the finitely
many low source modes. Y may be a finite lower bound on the output norm. -/
theorem reverse_sharp {U : Type*} (X Y : U → ℝ) (s a c C : ℝ) (t : ℕ)
    (hc : 0 < c) (hC : 0 ≤ C) (ha : a < reverseOrder s t)
    (tests : ∀ M : ℝ, ∃ u : U, ∃ R : ℝ, M < R ∧ X u ≤ C * R^a ∧
      c * R^(reverseOrder s t) ≤ Y u) :
    ¬ ∃ K : ℝ, 0 ≤ K ∧ ∀ u, Y u ≤ K * X u := by
  rintro ⟨K,hK,hbound⟩
  have hg : 0 < reverseOrder s t - a := sub_pos.mpr ha
  have hb : 0 ≤ K*C/c := by positivity
  have hp := Real.rpow_nonneg hb (reverseOrder s t - a)⁻¹
  obtain ⟨u,R,hR,hx,hy⟩ := tests ((K*C/c) ^ (reverseOrder s t - a)⁻¹)
  have hr := Real.rpow_lt_rpow hp hR hg
  rw [Real.rpow_inv_rpow hb hg.ne'] at hr
  have hpos : 0 < R := hp.trans_lt hR
  have hlt : K*C < R^(reverseOrder s t - a) * c := (div_lt_iff₀ hc).mp hr
  apply lt_irrefl (K * X u)
  calc
    K * X u ≤ K * (C * R^a) := mul_le_mul_of_nonneg_left hx hK
    _ = K*C * R^a := (mul_assoc _ _ _).symm
    _ < R^(reverseOrder s t - a) * c * R^a :=
      mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hpos a)
    _ = c * R^(reverseOrder s t) := by
      rw [mul_comm _ c, mul_assoc, ← Real.rpow_add hpos, sub_add_cancel]
    _ ≤ Y u := hy
    _ ≤ K * X u := hbound u

/-- Every fixed Sobolev norm tends to zero. Only summability at 3s/2
is required, with no uniform bound over all Sobolev orders. -/
theorem smooth_decay (s C : ℝ) (hs : 0 ≤ s) (d : ℝ → ℕ → ℝ) (Y : ℕ → ℝ)
    (hd : Summable (d (3*s/2))) (hn : ∀ n, 0 ≤ d (3*s/2) n)
    (hm : ∀ n, Monotone (fun a => d a n))
    (e : ℕ → ℕ → ℝ) (he : ∀ t ≥ 1, HasSum (e t) (Y t ^ 2))
    (hcell : ∀ t ≥ 1, ∀ n, e t n ≤ C^2 *
      (if rowMask t n then d (reverseOrder s t) n else 0)) :
    Tendsto Y atTop (𝓝 0) := by
  have hlim := (row_tail _ hd hn).const_mul (C^2)
  rw [mul_zero] at hlim
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_order.1 hlim).2 (r^2) (by positivity)] with t ht ht'
  let a (n : ℕ) := if rowMask t n then d (3*s/2) n else 0
  have ha : Summable a := by
    apply hd.of_norm_bounded
    intro n
    unfold a
    split
    · rw [Real.norm_eq_abs, abs_of_nonneg (hn n)]
    · simpa using hn n
  have hbound : Y t ^ 2 ≤ C^2 * ∑' n, a n := by
    have h := ha.hasSum.mul_left (C^2)
    rw [← (he t ht).tsum_eq, ← h.tsum_eq]
    refine (he t ht).summable.tsum_le_tsum ?_ h.summable
    intro n
    apply (hcell t ht n).trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    unfold a
    split
    · exact hm n (reverseOrder_le s hs t ht)
    · exact le_rfl
  rw [Real.dist_eq, sub_zero, abs_lt]
  have hlt : Y t ^ 2 < r ^ 2 := hbound.trans_lt ht'
  constructor <;> nlinarith

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (B : Blocks H)
variable {W T : H →L[ℝ] H}

/-- Surjectivity onto the positive-row subspace is the extra hypothesis. -/
structure BackShift (W T : H →L[ℝ] H) : Prop extends Compression B W T where
  range_eq : ∀ z, W (T z) = B.proj (rowMask 1) z

private theorem drop_mask (w : ℕ → Bool) (hw : ∀ n, w n = true → rowMask 1 n = true)
    (z : H) : B.proj w (B.proj (rowMask 1) z) = B.proj w z := by
  apply B.ext_vector
  intro n
  rw [B.select, B.select, B.select]
  cases he : w n with
  | false => simp
  | true => simp [hw n he]

/-- Exact tail identity on the underlying normed space. -/
theorem backward_norm (h : BackShift B W T) (z : H) (t : ℕ) :
    ‖T^[t] z‖ = ‖B.proj (rowMask t) z‖ := by
  induction t generalizing z with
  | zero =>
    have he : B.proj (rowMask 0) z = z := by
      apply B.ext_vector
      intro n
      simp [B.select, rowMask]
    exact (congrArg (fun y : H => ‖y‖) he).symm
  | succ t ih =>
    have hw : recordStep (rowMask (t+1)) = rowMask t := by
      funext n
      simp [recordStep, rowMask, successorIndex]
    have hi (n : ℕ) (hn : rowMask (t+1) n = true) : rowMask 1 n = true := by
      simp only [rowMask, decide_eq_true_eq] at hn ⊢
      omega
    have he := projected_norm B h.toCompression (rowMask (t+1)) (T z)
    rw [h.range_eq, drop_mask B _ hi, hw] at he
    rw [Function.iterate_succ_apply, ih, he]

theorem backward_decay (h : BackShift B W T) (z : H) :
    Tendsto (fun t => T^[t] z) atTop (𝓝 0) := by
  have hlim := row_tail _ (B.parseval z).summable (fun n => sq_nonneg _)
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [(tendsto_order.1 hlim).2 (r^2) (by positivity)] with t ht
  have he : ‖B.proj (rowMask t) z‖ ^ 2 =
      ∑' n, if rowMask t n then ‖B.part n z‖ ^ 2 else 0 := by
    rw [← (B.parseval (B.proj (rowMask t) z)).tsum_eq]
    apply tsum_congr
    intro n
    rw [B.select]
    cases rowMask t n <;> simp
  rw [dist_zero_right, backward_norm B h]
  rw [← he] at ht
  exact lt_of_not_ge (fun hg => (not_le_of_gt ht) (pow_le_pow_left₀ hr.le hg 2))

def supportBits (z : H) (n : ℕ) : Bool :=
  if B.proj (singletonBit n) z = 0 then false else true

theorem supportBits_iff (z : H) (n : ℕ) :
    supportBits B z n = true ↔ B.part n z ≠ 0 := by
  have he : B.proj (singletonBit n) z = 0 ↔ B.part n z = 0 := by
    constructor
    · intro hz
      have h := B.select (singletonBit n) n z
      rw [hz, map_zero] at h
      simpa [singletonBit] using h.symm
    · intro hz
      apply B.ext_vector
      intro m
      by_cases hm : m = n <;> simp [B.select, singletonBit, hm, hz]
  simp [supportBits, he]

theorem support_step (h : BackShift B W T) (z : H) :
    supportBits B (T z) = recordStep (supportBits B z) := by
  funext n
  have hi (i : ℕ) (hi : singletonBit (successorIndex n) i = true) : rowMask 1 i = true := by
    simp only [singletonBit, decide_eq_true_eq] at hi
    simp [hi, rowMask, successorIndex]
  have he := successor_norm B h.toCompression n (T z)
  rw [h.range_eq, drop_mask B _ hi] at he
  have hz := congrArg (fun r : ℝ => r = 0) he
  simp only [norm_eq_zero] at hz
  simp only [supportBits, recordStep, hz]

theorem arithmetic_orbit (h : BackShift B W T) (z : H) (b : Tests)
    (hz : supportBits B z = frame b 0) (t : ℕ) :
    supportBits B (T^[t] z) = frame b t := by
  induction t with
  | zero => exact hz
  | succ t ih =>
    rw [Function.iterate_succ_apply', support_step B h, ih]
    exact funext (frame_step b t)

/-- Even a discontinuous equivariant right inverse would lift the all-one
record to a nonzero fixed vector, contradicting backward decay. -/
theorem no_section (h : BackShift B W T) :
    ¬ ∃ E : (ℕ → Bool) → H, (∀ w, supportBits B (E w) = w) ∧
      (∀ w, T (E w) = E (recordStep w)) := by
  rintro ⟨E,hs,he⟩
  let w : ℕ → Bool := fun _ => true
  have hf : T (E w) = E w := he w
  have hi (t : ℕ) : T^[t] (E w) = E w := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', ih, hf]
  have hl := backward_decay B h (E w)
  simp only [hi] at hl
  have hz : E w = 0 := tendsto_nhds_unique tendsto_const_nhds hl
  have hb := congrFun (hs w) 0
  rw [hz] at hb
  simp [supportBits, w] at hb

end EmporerAllDimensions.HerglotzDynamics.Cross.Next
end
