import CollatzReciprocalSummability20
import NaturalToLog

/-!
Static proof candidate, 30 December 2026. No Lean execution.
Use the saved endpoint module and the project's EndpointLimits imports.
The analytic input is the uniform count bound in BX34, with Y = 1 allowed
after increasing the constant. No clock estimate is needed in this file.
-/

set_option autoImplicit false
noncomputable section

namespace ConditionalClosure.Reciprocal20

open NaturalLogBridge Filter
open scoped BigOperators Topology

/-- Count actual positive starts through X, with an inclusive upper cutoff. -/
def prefixCount (p : ℕ → Prop) (X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 X).filter p).card

/-- This is the analytic obligation. OrbitTail quantifies over all times. -/
def PrefixTailBound (C g : ℝ) : Prop :=
  ∀ Y X : ℕ, 1 ≤ Y →
    (prefixCount (OrbitTail Y) X : ℝ) ≤ C * (Y : ℝ) ^ (-g) * (X : ℝ)

/-- Finite Abel summation preserves the same constant at every cutoff. -/
theorem weight_from_count (p : ℕ → Prop) (a : ℝ)
    (hc : ∀ X : ℕ, (prefixCount p X : ℝ) ≤ a * (X : ℝ)) (X : ℕ) :
    logWeight p X ≤ a * harmonic X := by
  classical
  have hp : ∀ N : ℕ, (∑ i ∈ Finset.range N, (indicator p (i + 1) - a)) ≤ 0 := by
    intro N
    rw [Finset.sum_sub_distrib, ← sum_positive_eq_sum_range (indicator p) N,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_nonpos, mul_comm (N : ℝ)]
    have he : (∑ n ∈ Finset.Icc 1 N, indicator p n) = (prefixCount p N : ℝ) := by
      unfold indicator prefixCount
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [he]
    exact hc N
  have h := weighted_prefix_le (fun i => indicator p (i + 1) - a)
    (fun i => ((i : ℝ) + 1)⁻¹) 0 hp
    (fun i => inv_nonneg.mpr (by positivity))
    (fun i => by
      apply inv_anti₀ (by positivity)
      push_cast
      linarith) X
  have hw : logWeight p X =
      ∑ i ∈ Finset.range X, indicator p (i + 1) * ((i : ℝ) + 1)⁻¹ := by
    rw [logWeight, sum_positive_eq_sum_range]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hi : p (i + 1) <;> simp [indicator, hi]
  rw [hw, harmonic_eq_sum_range, Finset.mul_sum]
  apply sub_nonpos.mp
  rw [← Finset.sum_sub_distrib]
  simpa only [sub_mul, zero_mul] using h

theorem fixed_weight {C g : ℝ} (h : PrefixTailBound C g)
    {Y : ℕ} (hY : 1 ≤ Y) (X : ℕ) :
    logWeight (OrbitTail Y) X ≤ C * (Y : ℝ) ^ (-g) * harmonic X :=
  weight_from_count (OrbitTail Y) _ (fun N => h Y N hY) X

/-- Any positive exponent supplies the existing normalized tail interface. -/
def toTaoTailInput {C g : ℝ} (hC : 0 ≤ C) (hg : 0 < g)
    (h : PrefixTailBound C g) : TaoTailInput where
  error Y := C * (Y : ℝ) ^ (-g)
  nonnegative Y := mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg Y) _)
  vanishes := by
    have ht : Tendsto (fun Y : ℕ => (Y : ℝ) ^ (-g)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hg).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using ht.const_mul C
  bound := by
    intro Y X hY hX
    unfold logMass
    exact (div_le_iff₀ (harmonic_pos (show 1 ≤ X by omega))).mpr
      (fixed_weight h (show 1 ≤ Y by omega) X)

/-- The fixed threshold can be chosen separately at each cutoff X. -/
theorem class_gap {C g : ℝ} (hC : 0 ≤ C) (hg : 0 < g)
    (h : PrefixTailBound C g) {Y X : ℕ} (hY : 2 ≤ Y) (hX : 2 ≤ X) :
    0 ≤ logMass Bad X - W Y X ∧
      logMass Bad X - W Y X ≤ C * (Y : ℝ) ^ (-g) :=
  bad_mass_tail_bound (toTaoTailInput hC hg h) hY hX

/-- The corresponding unnormalized error costs precisely the harmonic factor. -/
theorem class_weight_gap {C g : ℝ} (h : PrefixTailBound C g)
    {Y : ℕ} (hY : 1 ≤ Y) (X : ℕ) :
    0 ≤ logWeight Bad X - logWeight (SmallClasses Y) X ∧
      logWeight Bad X - logWeight (SmallClasses Y) X ≤
        C * (Y : ℝ) ^ (-g) * harmonic X := by
  constructor
  · exact sub_nonneg.mpr (logWeight_mono (fun _ hs => small_classes_subset_bad hs) X)
  · classical
    have hs : logWeight Bad X ≤ logWeight (SmallClasses Y) X + logWeight (OrbitTail Y) X := by
      unfold logWeight
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro n _
      by_cases hb : Bad n
      · rcases bad_subset_small_or_tail Y n hb with hc | ht
        · simp only [hb, hc, ite_true]
          exact le_add_of_nonneg_right (by split_ifs <;> positivity)
        · simp only [hb, ht, ite_true]
          exact le_add_of_nonneg_left (by split_ifs <;> positivity)
      · simp only [hb, ite_false]
        split_ifs <;> positivity
    linarith only [hs, fixed_weight h hY X]

private theorem harmonic_upper (X : ℕ) :
    harmonic X ≤ 1 + Real.log (X : ℝ) := by
  unfold ConditionalClosure.harmonic
  simpa only [_root_.harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] using _root_.harmonic_le_one_add_log X

private theorem weight_upper (p : ℕ → Prop) (X : ℕ) :
    logWeight p X ≤ harmonic X := by
  classical
  unfold logWeight harmonic
  apply Finset.sum_le_sum
  intro n _
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (Nat.cast_nonneg n)

private theorem weight_split (p q : ℕ → Prop) (R X : ℕ)
    (h : ∀ n : ℕ, R < n → p n → q n) :
    logWeight p X ≤ logWeight p R + logWeight q X := by
  classical
  let f : ℕ → ℝ := fun n => if p n then (n : ℝ)⁻¹ else 0
  let s := (Finset.Icc 1 X).filter (fun n => n ≤ R)
  have hsub : s ⊆ Finset.Icc 1 R := by
    intro n hn
    obtain ⟨hnX, hnR⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnX).1, hnR⟩
  have hle : (∑ n ∈ s, f n) ≤ logWeight p R := by
    change (∑ n ∈ s, f n) ≤ ∑ n ∈ Finset.Icc 1 R, f n
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n _ _
    dsimp [f]
    split_ifs <;> positivity
  refine le_trans ?_ (add_le_add hle (le_refl (logWeight q X)))
  unfold s
  rw [Finset.sum_filter, logWeight, logWeight, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  by_cases hn : n ≤ R
  · simp only [hn, ite_true, f]
    exact le_add_of_nonneg_right (by split_ifs <;> positivity)
  · by_cases hp : p n
    · simp [hn, hp, h n (lt_of_not_ge hn) hp]
    · simp only [hn, hp, ite_false, zero_add]
      split_ifs <;> positivity

private theorem above_cut (k n : ℕ) (hn : ⌊Real.exp ((2 : ℝ) ^ k)⌋₊ < n)
    (he : Exceptional20 n) : OrbitTail (((2 : ℕ) ^ k) ^ 20) n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr he.2.1
  have hl : (2 : ℝ) ^ k < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt hn').mpr (Nat.lt_of_floor_lt hn)
  have ht : ((2 : ℕ) ^ k) ^ 20 ≤ ⌊(Real.log (n : ℝ)) ^ 20⌋₊ := by
    apply Nat.le_floor
    push_cast
    exact pow_le_pow_left₀ (by positivity) hl.le 20
  exact ⟨he.2.1, fun t => lt_of_le_of_lt ht (he.2.2 t)⟩

private theorem ratio_eq (g : ℝ) (k : ℕ) :
    ((((2 : ℝ) ^ k) ^ 20) ^ (-g)) * (2 : ℝ) ^ k =
      ((2 : ℝ) ^ (1 - 20 * g)) ^ k := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [← Real.rpow_natCast_mul (pow_nonneg h2.le k) 20 (-g),
    ← Real.rpow_natCast_mul h2.le k, ← Real.rpow_mul_natCast h2.le (1 - 20 * g) k,
    ← Real.rpow_natCast 2 k, ← Real.rpow_add h2]
  congr 1
  push_cast
  ring

/-- The extra contribution up to log X = 2^(k+1) is at most 3 C q^k. -/
theorem step_bound {C g : ℝ} (hC : 0 ≤ C) (h : PrefixTailBound C g)
    (k X : ℕ) (hX : Real.log (X : ℝ) ≤ (2 : ℝ) ^ (k + 1)) :
    logWeight Exceptional20 X ≤
      logWeight Exceptional20 ⌊Real.exp ((2 : ℝ) ^ k)⌋₊ +
        3 * C * ((2 : ℝ) ^ (1 - 20 * g)) ^ k := by
  have hh : harmonic X ≤ 3 * (2 : ℝ) ^ k := by
    have one : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ] at hX
    linarith [harmonic_upper X]
  refine (weight_split Exceptional20 _ _ X (above_cut k)).trans ?_
  refine add_le_add le_rfl ?_
  have hb := fixed_weight h (Y := ((2 : ℕ) ^ k) ^ 20)
    (one_le_pow₀ (one_le_pow₀ (by norm_num))) X
  push_cast at hb
  refine hb.trans ?_
  refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ C * (((2 : ℝ) ^ k) ^ 20) ^ (-g)
    from mul_nonneg hC (Real.rpow_nonneg (by positivity) _))).trans ?_
  rw [← ratio_eq g k]
  exact le_of_eq (by ring)

private theorem log_cut (j : ℕ) :
    Real.log (⌊Real.exp ((2 : ℝ) ^ j)⌋₊ : ℝ) ≤ (2 : ℝ) ^ j := by
  let R := ⌊Real.exp ((2 : ℝ) ^ j)⌋₊
  change Real.log (R : ℝ) ≤ _
  by_cases hr : R = 0
  · rw [hr, Nat.cast_zero, Real.log_zero]
    positivity
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr))).mpr
    (Nat.floor_le (Real.exp_pos _).le)

/-- Quantitative tail after the j-th cutoff, uniform in the upper limit X. -/
theorem geometric_tail {C g : ℝ} (hC : 0 ≤ C) (hg : 1 < 20 * g)
    (h : PrefixTailBound C g) (j X : ℕ) :
    logWeight Exceptional20 X ≤ logWeight Exceptional20 ⌊Real.exp ((2 : ℝ) ^ j)⌋₊ +
      (3 * C / (1 - (2 : ℝ) ^ (1 - 20 * g))) * ((2 : ℝ) ^ (1 - 20 * g)) ^ j := by
  let q : ℝ := (2 : ℝ) ^ (1 - 20 * g)
  let D : ℝ := 3 * C / (1 - q)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 - 20 * g)
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
      (sub_neg.mpr hg)
  have hD : 0 ≤ D := div_nonneg (by positivity) (sub_nonneg.mpr hq1.le)
  have hDq : D * (1 - q) = 3 * C := div_mul_cancel₀ _ (sub_pos.mpr hq1).ne'
  let R := fun i : ℕ => ⌊Real.exp ((2 : ℝ) ^ i)⌋₊
  have aux : ∀ k N : ℕ, Real.log (N : ℝ) ≤ (2 : ℝ) ^ (j + k) →
      logWeight Exceptional20 N + D * q ^ (j + k) ≤
        logWeight Exceptional20 (R j) + D * q ^ j := by
    intro k
    induction k with
    | zero =>
      intro N hN
      rw [Nat.add_zero] at hN ⊢
      have hNR : N ≤ R j := by
        by_cases hn : N = 0
        · simp [hn]
        exact Nat.le_floor
          ((Real.log_le_iff_le_exp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mp hN)
      refine add_le_add ?_ le_rfl
      classical
      unfold logWeight
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        obtain ⟨hl, hh⟩ := Finset.mem_Icc.mp hn
        exact Finset.mem_Icc.mpr ⟨hl, hh.trans hNR⟩
      · intro n _ _
        split_ifs <;> positivity
    | succ k ih =>
      intro N hN
      rw [Nat.add_succ] at hN ⊢
      have hs : logWeight Exceptional20 N ≤
          logWeight Exceptional20 (R (j + k)) + 3 * C * q ^ (j + k) :=
        step_bound hC h (j + k) N hN
      rw [pow_succ]
      linarith only [hs, ih (R (j + k)) (log_cut (j + k)),
        congrArg (fun z : ℝ => z * q ^ (j + k)) hDq]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Real.log (X : ℝ)) (show (1 : ℝ) < 2 by norm_num)
  have hx : Real.log (X : ℝ) ≤ (2 : ℝ) ^ (j + k) :=
    hk.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  exact (le_add_of_nonneg_right (mul_nonneg hD (pow_nonneg hq.le (j + k)))).trans
    (aux k X hx)

/-- The first block costs at most two units of harmonic weight. -/
theorem explicit_bound {C g : ℝ} (hC : 0 ≤ C) (hg : 1 < 20 * g)
    (h : PrefixTailBound C g) (X : ℕ) :
    logWeight Exceptional20 X ≤ 2 + 3 * C / (1 - (2 : ℝ) ^ (1 - 20 * g)) := by
  have h0 := geometric_tail hC hg h 0 X
  have hr := log_cut 0
  simp only [pow_zero, mul_one] at h0 hr
  refine h0.trans (add_le_add ?_ le_rfl)
  refine (weight_upper _ _).trans ((harmonic_upper _).trans ?_)
  linarith only [hr]

/-- Exact saved endpoint, with the BX34 count estimate exposed. -/
theorem of_prefix_tail {C g : ℝ} (hC : 0 ≤ C) (hg : 1 < 20 * g)
    (h : PrefixTailBound C g) : COLLATZ_RECIPROCAL_SUMMABILITY_20 :=
  ⟨_, explicit_bound hC hg h⟩

theorem of_bx34_count {C : ℝ} (hC : 0 ≤ C)
    (h : PrefixTailBound C (5001 / 100000)) :
    COLLATZ_RECIPROCAL_SUMMABILITY_20 ∧ Nonempty TaoTailInput :=
  ⟨of_prefix_tail hC (by norm_num : (1 : ℝ) < 20 * (5001 / 100000)) h,
    ⟨toTaoTailInput hC (by norm_num : (0 : ℝ) < 5001 / 100000) h⟩⟩

end ConditionalClosure.Reciprocal20
