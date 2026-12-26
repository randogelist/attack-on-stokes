import Spine.SunSine
import Spine.SunAbelKernel
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-! On the positive interval the odd extension doubles each sine moment.
At a fixed Abel radius the paired expansion is dominated by a geometric
series times the product of two integrable densities. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory

private theorem sunAbel_transfer {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {F : ℕ → X → ℝ} {f g : X → ℝ}
    (hi : ∀ i, Integrable (F i) μ) (hg : Integrable g μ) (hp : ∀ x, 0 ≤ g x)
    (hb : ∀ i x, |F i x| ≤ r ^ i * g x) (ht : ∀ x, HasSum (fun i => F i x) (f x)) :
    Integrable f μ ∧ Tendsto (fun n => ∫ x, ∑ i ∈ Finset.range n, F i x ∂μ)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  let P (n : ℕ) (x : X) := ∑ i ∈ Finset.range n, F i x
  let G (x : X) := (1-r)⁻¹ * g x
  have hm (n : ℕ) : AEStronglyMeasurable (P n) μ :=
    (integrable_finsetSum (Finset.range n) (fun i _ => hi i)).aestronglyMeasurable
  have hG : Integrable G μ := hg.const_mul _
  have bound (n : ℕ) (x : X) : ‖P n x‖ ≤ G x := by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (s := Finset.range n) (fun i _ => hb i x)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (sum_le_hasSum (Finset.range n) (fun i _ => pow_nonneg hr.1.le i)
        (hasSum_geometric_of_lt_one hr.1.le hr.2)) (hp x)
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => P n x) atTop (𝓝 (f x)) :=
    Eventually.of_forall fun x => (ht x).tendsto_sum_nat
  refine ⟨hG.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_,
    tendsto_integral_of_dominated_convergence G hm hG
      (fun n => Eventually.of_forall (bound n)) hl⟩
  filter_upwards [hl] with x hx
  exact le_of_tendsto hx.norm (Eventually.of_forall fun n => bound n x)

private theorem sunAbel_sin_int {μ : Measure ℝ} {w : ℝ → ℝ}
    (hi : Integrable w μ) (i : ℕ) :
    Integrable (fun x => w x * Real.sin (((i+1 : ℕ) : ℝ) * x)) μ := by
  have hc : Continuous (fun x : ℝ => Real.sin (((i+1 : ℕ) : ℝ) * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  exact Integrable.mul_bdd (c := 1) hi hc.aestronglyMeasurable
    (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _))

theorem sunAbel_sineMoment {d a : ℝ} {w : ℝ → ℝ} (hd : 0 ≤ d) (ha : d ≤ a)
    (hi : IntegrableOn (sunOddTest d a w) (sunOddDomain d a)) (i : ℕ) :
    sunSineMoment (sunOddDomain d a) (sunOddTest d a w) i =
      2 * ∫ x, w x * Real.sin (((i+1 : ℕ) : ℝ) * x) ∂sunGapMeasure d a := by
  unfold sunSineMoment
  rw [sunOdd_split hd ha (sunAbel_sin_int hi i), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
    with x hx
  rw [sunOddTest_neg, sunOddTest_pos hd hx, mul_neg, Real.sin_neg]
  ring

private theorem sunAbel_mode_bound {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (i : ℕ) (x y b c : ℝ) :
    |2 * r^(i+1) / ((i+1 : ℕ) : ℝ) *
      (b * Real.sin (((i+1 : ℕ) : ℝ) * x) * (c * Real.sin (((i+1 : ℕ) : ℝ) * y)))|
      ≤ r ^ i * (2 * (|b| * |c|)) := by
  have h₀ : 0 ≤ 2 * r^(i+1) := mul_nonneg zero_le_two (pow_nonneg hr.1.le _)
  have h₁ : (1 : ℝ) ≤ ((i+1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.succ_pos i)
  have hc : 0 ≤ 2 * r^(i+1) / ((i+1 : ℕ) : ℝ) := div_nonneg h₀ (zero_le_one.trans h₁)
  have hu : 2 * r^(i+1) / ((i+1 : ℕ) : ℝ) ≤ 2 * r^i := by
    refine (div_le_self h₀ h₁).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hr.1.le _) hr.2.le
  rw [abs_mul, abs_of_nonneg hc, abs_mul, abs_mul, abs_mul,
    show r ^ i * (2 * (|b| * |c|)) = 2 * r^i * (|b| * |c|) by ring]
  exact mul_le_mul hu (mul_le_mul
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (hc.trans hu)

theorem sunAbel_pair_bound {d a r B : ℝ} {w : ℝ → ℝ}
    (hd : 0 ≤ d) (ha : d ≤ a) (hr : r ∈ Set.Ioo (0:ℝ) 1)
    (hi : IntegrableOn (sunOddTest d a w) (sunOddDomain d a))
    (hb : ∀ N, sunSineSum (sunOddDomain d a) (sunOddTest d a w) N ≤ B) :
    Integrable (fun p : ℝ × ℝ => w p.1 * (sunAbelD r p.1 p.2 * w p.2))
      ((sunGapMeasure d a).prod (sunGapMeasure d a)) ∧
    2 * (∫ p : ℝ × ℝ, w p.1 * (sunAbelD r p.1 p.2 * w p.2)
      ∂(sunGapMeasure d a).prod (sunGapMeasure d a)) ≤ B := by
  let μ := sunGapMeasure d a
  haveI : SFinite μ := by unfold μ sunGapMeasure; infer_instance
  have hw : Integrable w μ := by
    have hu : IntegrableOn (sunOddTest d a w) (Ioo d a) := hi.mono_set subset_union_left
    refine Integrable.congr hu ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := d) (b := a))]
      with x hx using sunOddTest_pos hd hx w
  let v (i : ℕ) (x : ℝ) := w x * Real.sin (((i+1 : ℕ) : ℝ) * x)
  let c (i : ℕ) := 2 * r^(i+1) / ((i+1 : ℕ) : ℝ)
  let F (i : ℕ) (p : ℝ × ℝ) := c i * (v i p.1 * v i p.2)
  let G (p : ℝ × ℝ) := 2 * (|w p.1| * |w p.2|)
  let f (p : ℝ × ℝ) := w p.1 * (sunAbelD r p.1 p.2 * w p.2)
  have hF (i : ℕ) : Integrable (F i) (μ.prod μ) :=
    ((sunAbel_sin_int hw i).mul_prod (sunAbel_sin_int hw i)).const_mul (c i)
  have hG : Integrable G (μ.prod μ) := (hw.abs.mul_prod hw.abs).const_mul 2
  have hpos (p : ℝ × ℝ) : 0 ≤ G p :=
    mul_nonneg zero_le_two (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hbound (i : ℕ) (p : ℝ × ℝ) : |F i p| ≤ r ^ i * G p :=
    sunAbel_mode_bound hr i p.1 p.2 (w p.1) (w p.2)
  have hsum (p : ℝ × ℝ) : HasSum (fun i => F i p) (f p) := by
    refine (((sunAbelD_hasSum hr p.1 p.2).mul_right (w p.2)).mul_left (w p.1)).congr_fun ?_
    intro i
    unfold F v c
    ring
  obtain ⟨hint, hlim⟩ := sunAbel_transfer hr hF hG hpos hbound hsum
  refine ⟨hint, le_of_tendsto (hlim.const_mul 2) (Eventually.of_forall ?_)⟩
  intro N
  refine le_trans ?_ (hb N)
  rw [integral_finsetSum _ (fun i _ => hF i), Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  change 2 * (∫ p, c i * (v i p.1 * v i p.2) ∂μ.prod μ) ≤ _
  rw [integral_const_mul, integral_prod_mul, sunAbel_sineMoment hd ha hi]
  change 2 * (c i * ((∫ x, v i x ∂μ) * ∫ x, v i x ∂μ)) ≤
    (2 * ∫ x, v i x ∂μ)^2 / ((i+1 : ℕ) : ℝ)
  let A := (2 * ∫ x, v i x ∂μ)^2 / ((i+1 : ℕ) : ℝ)
  have hA : 0 ≤ A := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  refine le_trans (b := r^(i+1) * A) ?_
    (mul_le_of_le_one_left hA (pow_le_one₀ hr.1.le hr.2.le))
  unfold c A
  exact le_of_eq (by ring)

#print axioms sunAbel_sineMoment
#print axioms sunAbel_pair_bound

end SteklovOdd
