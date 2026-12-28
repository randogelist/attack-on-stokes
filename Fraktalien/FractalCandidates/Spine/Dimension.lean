import FractalCandidates.Spine.Basic

/-!
BX02.  Variable finite alphabets and Hausdorff dimension.
The upper bound uses finite prefix covers. For the lower bound we recover
the usual base-q expansion from the code. The resulting Hölder map covers
[0,1], which avoids building a separate measure on the sequence space.
-/

noncomputable section

open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace FractalCandidates

section Coding

variable {q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def code (d : ℕ → Fin q → E) (x : ℕ → Fin q) : E :=
  ∑' n, w n • d n (x n)

structure Alphabet (d : ℕ → Fin q → E) (δ L B : ℝ) : Prop where
  card : 2 ≤ q
  pos : 0 < δ
  nonneg : 0 ≤ L
  gap : L < 3 * δ
  bounded : ∀ n i, ‖d n i‖ ≤ B
  separated : ∀ n i j, i ≠ j → δ ≤ dist (d n i) (d n j)
  diam : ∀ n i j, dist (d n i) (d n j) ≤ L

structure CodeSpec (d : ℕ → Fin q → E) : Prop where
  inj : Function.Injective (code d)
  embedding : Topology.IsEmbedding (code d)
  dimension : dimH (Set.range (code d)) = ENNReal.ofReal (Real.log q / Real.log 4)

variable [CompleteSpace E] {d : ℕ → Fin q → E} {δ L B : ℝ}

theorem summable_code (hs : ScaleSpec) (hd : Alphabet d δ L B) (x : ℕ → Fin q) :
    Summable (fun n => w n • d n (x n)) := by
  have hw : Summable w := hs.total.summable
  refine Summable.of_norm_bounded (hw.mul_right B) fun n => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs.wpos n)]
  exact mul_le_mul_of_nonneg_left (hd.bounded n _) (hs.wpos n).le

theorem continuous_code (hs : ScaleSpec) (hd : Alphabet d δ L B) :
    Continuous (code d) := by
  have hw : Summable w := hs.total.summable
  unfold code
  refine continuous_tsum (u := fun n => w n * B) ?_ (hw.mul_right B) ?_
  · intro n
    have hc : Continuous (d n) := continuous_of_discreteTopology
    exact continuous_const.smul (hc.comp (continuous_apply n))
  · intro n x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs.wpos n)]
    exact mul_le_mul_of_nonneg_left (hd.bounded n _) (hs.wpos n).le

/-- Uniform remainder estimate after any given prefix. -/
theorem code_remainder (hs : ScaleSpec) (hd : Alphabet d δ L B)
    (x y : ℕ → Fin q) (j : ℕ) :
    ‖code d x - code d y -
      ∑ i ∈ Finset.range j, (w i • d i (x i) - w i • d i (y i))‖ ≤ S j * L := by
  have h := (summable_code hs hd x).sub (summable_code hs hd y)
  unfold code
  rw [← (summable_code hs hd x).tsum_sub (summable_code hs hd y),
      ← h.sum_add_tsum_nat_add j, add_sub_cancel_left]
  refine tsum_of_norm_bounded ((hs.tail j).mul_right L) fun k => ?_
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hs.wpos _), ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (hd.diam _ _ _) (hs.wpos _).le

private theorem scale_bounds (hs : ScaleSpec) (n : ℕ) :
    (1 : ℝ) / 32 ≤ 4 ^ n * S n ∧ (4 : ℝ) ^ n * S n ≤ S 0 := by
  have hm : Antitone (fun j => (4 : ℝ) ^ j * S j) := by
    refine antitone_nat_of_succ_le fun j => ?_
    have hj := hs.lower j
    unfold w at hj
    change (4 : ℝ) ^ (j+1) * S (j+1) ≤ 4 ^ j * S j
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨le_of_tendsto hs.asymp ((eventually_ge_atTop n).mono fun _ h => hm h),
    by simpa using hm (Nat.zero_le n)⟩

theorem code_dist_upper (hs : ScaleSpec) (hd : Alphabet d δ L B)
    (x y : ℕ → Fin q) (n : ℕ) (hxy : ∀ i < n, x i = y i) :
    dist (code d x) (code d y) ≤ S 0 * L / 4 ^ n := by
  have hz : (∑ i ∈ Finset.range n, (w i • d i (x i) - w i • d i (y i))) = 0 := by
    exact Finset.sum_eq_zero fun i hi => by rw [hxy i (Finset.mem_range.mp hi), sub_self]
  have hr := code_remainder hs hd x y n
  rw [hz, sub_zero, ← dist_eq_norm] at hr
  apply hr.trans
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 ^ n)]
  calc
    _ = (4 : ℝ) ^ n * S n * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (scale_bounds hs n).2 hd.nonneg

theorem code_dist_lower (hs : ScaleSpec) (hd : Alphabet d δ L B)
    (x y : ℕ → Fin q) (hxy : x ≠ y) :
    ((3 * δ - L) / 128) / 4 ^ (PiNat.firstDiff x y) ≤ dist (code d x) (code d y) := by
  let j := PiNat.firstDiff x y
  have hz : (∑ i ∈ Finset.range j, (w i • d i (x i) - w i • d i (y i))) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : x i = y i := PiNat.apply_eq_of_lt_firstDiff (Finset.mem_range.mp hi)
    rw [hi', sub_self]
  have hr := code_remainder hs hd x y (j+1)
  rw [Finset.sum_range_succ, hz, zero_add, ← smul_sub] at hr
  let a := code d x - code d y
  let b := w j • (d j (x j) - d j (y j))
  have hb : w j * δ ≤ ‖b‖ := by
    unfold b
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs.wpos j), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hd.separated _ _ _ (PiNat.apply_firstDiff_ne hxy))
      (hs.wpos j).le
  have ha : ‖b‖ ≤ ‖a‖ + S (j+1) * L := by
    calc
      ‖b‖ = ‖a - (a - b)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a‖ + ‖a - b‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl hr
  have aux : (1 / 128 : ℝ) ≤ 4 ^ j * S (j+1) := by
    have h := (scale_bounds hs (j+1)).1
    rw [pow_succ] at h
    linarith
  change ((3 * δ - L) / 128) / 4 ^ j ≤ dist _ _
  rw [dist_eq_norm]
  calc
    _ ≤ (3 * δ - L) * S (j+1) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 ^ j)]
      nlinarith only [mul_le_mul_of_nonneg_left aux (sub_nonneg.mpr hd.gap.le)]
    _ ≤ ‖a‖ := by linarith [hb.trans ha, mul_le_mul_of_nonneg_right (hs.lower j).le hd.pos.le]

theorem code_injective (hs : ScaleSpec) (hd : Alphabet d δ L B) :
    Function.Injective (code d) := by
  intro x y he
  by_contra hxy
  have h := code_dist_lower hs hd x y hxy
  rw [he, dist_self] at h
  have hp := sub_pos.mpr hd.gap
  exact (not_lt.mpr h) (by positivity)

theorem code_embedding (hs : ScaleSpec) (hd : Alphabet d δ L B) :
    Topology.IsEmbedding (code d) :=
  ((continuous_code hs hd).isClosedEmbedding (code_injective hs hd)).isEmbedding

end Coding

/-- The symbolic dimension lemma, independent of zeta and linear structure. -/
def DimensionBridge : Prop :=
  ∀ {q : ℕ} {E : Type} [MetricSpace E] {f : (ℕ → Fin q) → E} {c C : ℝ},
    2 ≤ q → 0 < c → 0 ≤ C → Function.Injective f →
    (∀ x y, x ≠ y → c / 4 ^ (PiNat.firstDiff x y) ≤ dist (f x) (f y)) →
    (∀ (x y : ℕ → Fin q) (n : ℕ), (∀ i < n, x i = y i) → dist (f x) (f y) ≤ C / 4 ^ n) →
    dimH (Set.range f) = ENNReal.ofReal (Real.log q / Real.log 4)

section Symbolic

variable {q : ℕ} {E : Type} [MetricSpace E] {f : (ℕ → Fin q) → E}

private theorem fourth_power_identity (hq : 2 ≤ q) {t : ℝ}
    (ht : t = Real.log q / Real.log 4) (n : ℕ) :
    ((4 : ℝ)^n)^t = (q : ℝ)^n := by
  have hql : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hc : (4 : ℝ)^t = (q : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), ht,
      mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne',
      Real.exp_log (by linarith : 0 < (q : ℝ))]
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 4), mul_comm (n : ℝ),
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 4), hc]

private theorem prefix_upper {C : ℝ} (hq : 2 ≤ q) (hC : 0 ≤ C)
    (hu : ∀ (x y : ℕ → Fin q) (n : ℕ), (∀ i < n, x i = y i) → dist (f x) (f y) ≤ C / 4 ^ n)
    (t : ℝ≥0) (ht : (t : ℝ) = Real.log q / Real.log 4) :
    dimH (Set.range f) ≤ (t : ℝ≥0∞) := by
  classical
  borelize E
  let r (n : ℕ) := ENNReal.ofReal (C / (4 : ℝ)^n)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹) (by norm_num : (4 : ℝ)⁻¹ < 1)).const_mul C
    simpa only [r, inv_pow, div_eq_mul_inv, mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal h
  let U (n : ℕ) (p : Fin n → Fin q) := f '' {x : ℕ → Fin q | ∀ i : Fin n, x i = p i}
  have hd (n : ℕ) (p : Fin n → Fin q) : Metric.ediam (U n p) ≤ r n := by
    apply Metric.ediam_le
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [edist_dist]
    apply ENNReal.ofReal_le_ofReal
    exact hu x y n fun i hi => (hx ⟨i,hi⟩).trans (hy ⟨i,hi⟩).symm
  have hcov (n : ℕ) : Set.range f ⊆ ⋃ p, U n p := by
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨fun i : Fin n => x i, x, fun _ => rfl, rfl⟩
  apply dimH_le_of_hausdorffMeasure_ne_top
  have hμ := hausdorffMeasure_le_liminf_sum (t : ℝ) (Set.range f) r hr U
    (Eventually.of_forall hd) (Eventually.of_forall hcov)
  refine ne_of_lt (hμ.trans_lt (lt_of_le_of_lt ?_
    (show ENNReal.ofReal (C ^ (t : ℝ)) < ∞ from ENNReal.ofReal_lt_top)))
  apply liminf_le_of_frequently_le'
  refine (Eventually.of_forall fun n => ?_).frequently
  calc
    _ ≤ ∑ _p : Fin n → Fin q, r n ^ (t : ℝ) :=
      Finset.sum_le_sum fun p _ => ENNReal.rpow_le_rpow (hd n p) t.coe_nonneg
    _ = ENNReal.ofReal (C ^ (t : ℝ)) := by
      have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
      unfold r
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ C / (4 : ℝ)^n) t.coe_nonneg,
        ← ENNReal.ofReal_nsmul, nsmul_eq_mul, Nat.cast_pow,
        Real.div_rpow hC (by positivity : (0 : ℝ) ≤ 4^n), fourth_power_identity hq ht,
        mul_div_cancel₀ _ (by positivity : (q : ℝ)^n ≠ 0)]

set_option maxHeartbeats 600000 in
private theorem prefix_lower {c : ℝ} (hq : 2 ≤ q) (hc : 0 < c) (hf : Function.Injective f)
    (hl : ∀ x y, x ≠ y → c / 4 ^ (PiNat.firstDiff x y) ≤ dist (f x) (f y))
    (t : ℝ≥0) (ht : (t : ℝ) = Real.log q / Real.log 4) (htp : 0 < t) :
    (t : ℝ≥0∞) ≤ dimH (Set.range f) := by
  classical
  letI : NeZero q := ⟨by omega⟩
  let g : E → ℝ := fun z => Real.ofDigits (Function.invFun f z)
  have hg (x) : g (f x) = Real.ofDigits x := by
    unfold g
    rw [Function.leftInverse_invFun hf x]
  let K : ℝ≥0 := ⟨(c ^ (t : ℝ))⁻¹, by positivity⟩
  have hhold : HolderOnWith K t g (Set.range f) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    by_cases hxy : x = y
    · simp [hxy]
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg t.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    rw [hg, hg, Real.dist_eq]
    let j := PiNat.firstDiff x y
    have hprefix : ∀ i < j, x i = y i := by
      intro i hi
      exact PiNat.apply_eq_of_lt_firstDiff (E := fun _ => Fin q) (x := x) (y := y) (n := i) hi
    calc
      _ ≤ ((q : ℝ) ^ j)⁻¹ :=
        Real.abs_ofDigits_sub_ofDigits_le (b := q) (x := x) (y := y) (n := j) hprefix
      _ = (K : ℝ) * (c / 4 ^ j) ^ (t : ℝ) := by
        change _ = (c ^ (t : ℝ))⁻¹ * _
        rw [Real.div_rpow hc.le (by positivity : (0 : ℝ) ≤ 4^j), fourth_power_identity hq ht,
          ← mul_div_assoc, inv_mul_cancel₀ (by positivity : c ^ (t : ℝ) ≠ 0), one_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (hl x y hxy) t.coe_nonneg) K.coe_nonneg
  have hinc : Set.Icc (0 : ℝ) 1 ⊆ g '' Set.range f := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Real.ofDigits_SurjOn (b := q) hq hz
    exact ⟨f x, ⟨x,rfl⟩, hg x⟩
  have hone : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.dimH_of_mem_nhds (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1/2)
        (by norm_num : (1 : ℝ)/2 < 1)), Module.finrank_self, Nat.cast_one]
  have h := (dimH_mono hinc).trans (hhold.dimH_image_le htp)
  rw [hone, ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.mpr htp.ne'))
    (Or.inl ENNReal.coe_ne_top), one_mul] at h
  exact h

theorem dimensionBridge : DimensionBridge := by
  intro q E _ f c C hq hc hC hf hl hu
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q from hq)
  have hp := div_pos (Real.log_pos hq') (Real.log_pos (by norm_num : (1 : ℝ) < 4))
  let t : ℝ≥0 := ⟨Real.log q / Real.log 4, hp.le⟩
  rw [ENNReal.ofReal_eq_coe_nnreal hp.le]
  exact le_antisymm (prefix_upper hq hC hu t rfl)
    (prefix_lower hq hc hf hl t rfl (show 0 < t from hp))

end Symbolic

theorem bx02 (hs : ScaleSpec) (hm : DimensionBridge)
    {q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Fin q → E} {δ L B : ℝ} (hd : Alphabet d δ L B) : CodeSpec d := by
  refine ⟨code_injective hs hd, code_embedding hs hd, ?_⟩
  exact hm hd.card (div_pos (sub_pos.mpr hd.gap) (by norm_num : (0 : ℝ) < 128))
    (mul_nonneg (hs.pos 0).le hd.nonneg) (code_injective hs hd)
    (code_dist_lower hs hd) (code_dist_upper hs hd)

theorem bx02_of_scale (hs : ScaleSpec)
    {q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {d : ℕ → Fin q → E} {δ L B : ℝ} (hd : Alphabet d δ L B) : CodeSpec d :=
  bx02 hs dimensionBridge hd

end FractalCandidates

end
