import Spine.CosinePrimitive
import Mathlib.Tactic.Linarith

/-! Orthogonality on [0, π] and finite Bessel bounds.
The index i denotes the positive frequency i+1. -/

namespace SteklovOdd

open MeasureTheory

private theorem half_cos_integral (a : ℝ) (ha : Real.sin (a * Real.pi) = 0) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos (a * x)) = if a = 0 then Real.pi else 0 := by
  by_cases hz : a = 0
  · simp [hz]
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (a * x) / a)
      (Real.cos (a * t)) t := by
    simpa only [mul_one, mul_div_cancel_right₀ _ hz] using
      (((hasDerivAt_id' t).const_mul a).sin.div_const a)
  have hc : Continuous (fun x : ℝ => Real.cos (a * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _), ha, mul_zero, Real.sin_zero, sub_self, if_neg hz]

private theorem half_trig_pair (i j : ℕ) :
    ((∫ x in (0 : ℝ)..Real.pi, Real.cos (((i + 1 : ℕ) : ℝ) * x) *
      Real.cos (((j + 1 : ℕ) : ℝ) * x)) = if i = j then Real.pi / 2 else 0) ∧
    ((∫ x in (0 : ℝ)..Real.pi, Real.sin (((i + 1 : ℕ) : ℝ) * x) *
      Real.sin (((j + 1 : ℕ) : ℝ) * x)) = if i = j then Real.pi / 2 else 0) := by
  let a : ℝ := ((i + 1 : ℕ) : ℝ)
  let b : ℝ := ((j + 1 : ℕ) : ℝ)
  have ha : Real.sin (a * Real.pi) = 0 := Real.sin_nat_mul_pi (i + 1)
  have hb : Real.sin (b * Real.pi) = 0 := Real.sin_nat_mul_pi (j + 1)
  have hp : 0 < a + b :=
    add_pos (Nat.cast_pos.mpr (Nat.succ_pos i)) (Nat.cast_pos.mpr (Nat.succ_pos j))
  have hz : a - b = 0 ↔ i = j := by
    rw [sub_eq_zero]
    simp [a, b]
  have hd := half_cos_integral (a - b) (by rw [sub_mul, Real.sin_sub, ha, hb]; ring)
  have hs := half_cos_integral (a + b) (by rw [add_mul, Real.sin_add, ha, hb]; ring)
  have hc (w : ℝ) : Continuous (fun x => Real.cos (w * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have ht (w : ℝ) : Continuous (fun x => Real.sin (w * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hcc : IntervalIntegrable (fun x => Real.cos (a*x) * Real.cos (b*x)) volume 0 Real.pi := ((hc a).mul (hc b)).intervalIntegrable 0 Real.pi (μ := volume)
  have htt : IntervalIntegrable (fun x => Real.sin (a*x) * Real.sin (b*x)) volume 0 Real.pi := ((ht a).mul (ht b)).intervalIntegrable 0 Real.pi (μ := volume)
  simp only [sub_mul, Real.cos_sub, hz] at hd
  simp only [add_mul, Real.cos_add, if_neg hp.ne'] at hs
  rw [intervalIntegral.integral_add hcc htt] at hd
  rw [intervalIntegral.integral_sub hcc htt] at hs
  change ((∫ x in (0 : ℝ)..Real.pi, Real.cos (a * x) * Real.cos (b * x)) =
    if i = j then Real.pi / 2 else 0) ∧
    ((∫ x in (0 : ℝ)..Real.pi, Real.sin (a * x) * Real.sin (b * x)) =
    if i = j then Real.pi / 2 else 0)
  by_cases h : i = j
  · rw [if_pos h] at hd ⊢
    constructor <;> linarith only [hd, hs]
  · rw [if_neg h] at hd ⊢
    constructor <;> linarith only [hd, hs]

theorem half_cosine_pair (i j : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.cos (((i + 1 : ℕ) : ℝ) * x) *
      Real.cos (((j + 1 : ℕ) : ℝ) * x)) = if i = j then Real.pi / 2 else 0 :=
  (half_trig_pair i j).1

theorem half_sine_pair (i j : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, Real.sin (((i + 1 : ℕ) : ℝ) * x) *
      Real.sin (((j + 1 : ℕ) : ℝ) * x)) = if i = j then Real.pi / 2 else 0 :=
  (half_trig_pair i j).2

private noncomputable def halfSum (U : ℕ → ℝ → ℝ) (v : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, v i * U i x

private theorem halfSum_continuous {U : ℕ → ℝ → ℝ} (hU : ∀ i, Continuous (U i))
    (v : ℕ → ℝ) (N : ℕ) : Continuous (halfSum U v N) := by
  unfold halfSum
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (hU i)

private theorem halfSum_integral {U : ℕ → ℝ → ℝ} (hU : ∀ i, Continuous (U i))
    {f : ℝ → ℝ} (hf : Continuous f) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, f x * halfSum U v N x) =
      ∑ i ∈ Finset.range N, v i * ∫ x in (0 : ℝ)..Real.pi, f x * U i x := by
  simp only [halfSum, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (s := Finset.range N)
    (f := fun i x => f x * (v i * U i x))
    (fun i _ => (hf.mul (continuous_const.mul (hU i))).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  exact mul_left_comm _ _ _

private theorem halfSum_sq {U : ℕ → ℝ → ℝ} (hU : ∀ i, Continuous (U i))
    (ho : ∀ i j, (∫ x in (0 : ℝ)..Real.pi, U i x * U j x) =
      if i = j then Real.pi / 2 else 0) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, (halfSum U v N x) ^ 2) =
      Real.pi / 2 * ∑ i ∈ Finset.range N, (v i) ^ 2 := by
  have hs := halfSum_continuous hU v N
  simp only [pow_two]
  rw [halfSum_integral hU hs, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have he (x : ℝ) : halfSum U v N x * U i x = U i x * halfSum U v N x := mul_comm _ _
  simp only [he]
  rw [halfSum_integral hU (hU i), Finset.sum_eq_single_of_mem i hi]
  · rw [ho, if_pos rfl]
    ring
  · intro j _ hji
    rw [ho, if_neg hji.symm, mul_zero]

private theorem halfSum_bessel {U : ℕ → ℝ → ℝ} (hU : ∀ i, Continuous (U i))
    (ho : ∀ i j, (∫ x in (0 : ℝ)..Real.pi, U i x * U j x) =
      if i = j then Real.pi / 2 else 0) {f : ℝ → ℝ} (hf : Continuous f) (N : ℕ) :
    (2 / Real.pi) * ∑ i ∈ Finset.range N, (∫ x in (0 : ℝ)..Real.pi, f x * U i x) ^ 2 ≤
      ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 := by
  let m (i : ℕ) := ∫ x in (0 : ℝ)..Real.pi, f x * U i x
  let S := halfSum U m N
  let C := Real.pi / 2
  have hS : Continuous S := halfSum_continuous hU m N
  have hs : (∫ x in (0 : ℝ)..Real.pi, S x ^ 2) = C * ∑ i ∈ Finset.range N, m i ^ 2 :=
    halfSum_sq hU ho m N
  have hm : (∫ x in (0 : ℝ)..Real.pi, f x * S x) = ∑ i ∈ Finset.range N, m i ^ 2 := by
    simpa only [S, m, pow_two] using halfSum_integral hU hf m N
  have h₁ : Continuous (fun x => C ^ 2 * f x ^ 2) := continuous_const.mul (hf.pow 2)
  have h₂ : Continuous (fun x => (2 * C) * (f x * S x)) := continuous_const.mul (hf.mul hS)
  have h : 0 ≤ ∫ x in (0 : ℝ)..Real.pi, (C * f x - S x) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le fun _ => sq_nonneg _
  have he (x : ℝ) : (C * f x - S x) ^ 2 =
      (C ^ 2 * f x ^ 2 - (2 * C) * (f x * S x)) + S x ^ 2 := by ring
  simp only [he] at h
  rw [intervalIntegral.integral_add (f := fun x => C ^ 2 * f x ^ 2 - (2 * C) * (f x * S x))
      (g := fun x => S x ^ 2) ((h₁.sub h₂).intervalIntegrable _ _)
      ((hS.pow 2).intervalIntegrable _ _),
    intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hm, hs] at h
  have hb : ∑ i ∈ Finset.range N, m i ^ 2 ≤ C * ∫ x in (0 : ℝ)..Real.pi, f x ^ 2 := by
    apply le_of_mul_le_mul_left _ (half_pos Real.pi_pos : 0 < C)
    unfold C at h ⊢
    linarith only [h]
  change 2 / Real.pi * (∑ i ∈ Finset.range N, m i ^ 2) ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
  unfold C at hb
  linarith only [hb]

noncomputable def cosMoment (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, f x * Real.cos (((i + 1 : ℕ) : ℝ) * x)

noncomputable def sinMoment (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..Real.pi, f x * Real.sin (((i + 1 : ℕ) : ℝ) * x)

noncomputable def halfSeries (v : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, v i * Real.cos (((i + 1 : ℕ) : ℝ) * x)

private theorem half_cos_continuous (i : ℕ) :
    Continuous (fun x => Real.cos (((i + 1 : ℕ) : ℝ) * x)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

theorem continuous_halfSeries (v : ℕ → ℝ) (N : ℕ) : Continuous (halfSeries v N) :=
  halfSum_continuous (U := fun i x => Real.cos (((i + 1 : ℕ) : ℝ) * x))
    half_cos_continuous v N

theorem halfSeries_sq (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, (halfSeries v N x) ^ 2) =
      Real.pi / 2 * ∑ i ∈ Finset.range N, (v i) ^ 2 :=
  halfSum_sq (U := fun i x => Real.cos (((i + 1 : ℕ) : ℝ) * x))
    half_cos_continuous half_cosine_pair v N

theorem halfSeries_mean (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, halfSeries v N x) = 0 := by
  unfold halfSeries
  rw [intervalIntegral.integral_finsetSum (s := Finset.range N)
    (f := fun i x => v i * Real.cos (((i + 1 : ℕ) : ℝ) * x))
    (fun i _ => (continuous_const.mul (half_cos_continuous i)).intervalIntegrable _ _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hp : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
  rw [intervalIntegral.integral_const_mul, half_cos_integral _ (Real.sin_nat_mul_pi (i + 1)),
    if_neg hp.ne', mul_zero]

theorem integral_mul_halfSeries {f : ℝ → ℝ} (hf : Continuous f) (v : ℕ → ℝ) (N : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, f x * halfSeries v N x) =
      ∑ i ∈ Finset.range N, v i * cosMoment f i :=
  halfSum_integral (U := fun i x => Real.cos (((i + 1 : ℕ) : ℝ) * x))
    half_cos_continuous hf v N

theorem cosMoment_bessel {f : ℝ → ℝ} (hf : Continuous f) (N : ℕ) :
    (2 / Real.pi) * ∑ i ∈ Finset.range N, (cosMoment f i) ^ 2 ≤
      ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 :=
  halfSum_bessel (U := fun i x => Real.cos (((i + 1 : ℕ) : ℝ) * x))
    half_cos_continuous half_cosine_pair hf N

theorem sinMoment_bessel {f : ℝ → ℝ} (hf : Continuous f) (N : ℕ) :
    (2 / Real.pi) * ∑ i ∈ Finset.range N, (sinMoment f i) ^ 2 ≤
      ∫ x in (0 : ℝ)..Real.pi, (f x) ^ 2 :=
  halfSum_bessel (U := fun i x => Real.sin (((i + 1 : ℕ) : ℝ) * x))
    (fun _ => Real.continuous_sin.comp (continuous_const.mul continuous_id))
    half_sine_pair hf N

end SteklovOdd
