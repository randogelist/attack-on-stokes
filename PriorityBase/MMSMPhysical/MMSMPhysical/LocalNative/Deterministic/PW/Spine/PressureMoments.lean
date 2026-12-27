import MMSMPhysical.LocalNative.Deterministic.PW.Spine.RawProduct
import Mathlib.MeasureTheory.Integral.Prod

/-!
Absolute moments of velocity products and pressure. In each convolution,
split the polynomial weight between the inputs. The pressure multiplier
has norm at most one, including at the zero frequency.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open AttackOnStokes.Bridges.EuclideanSobolev
variable {d : ℕ}
local notation "X" => Euclidean.Space d

namespace Pairing

theorem shear {f g : X → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun z : X × X => f z.2 * g (z.1 - z.2)) (volume.prod volume) := by
  have hm : Measurable (fun z : X × X => f z.2 * g (z.1 - z.2)) :=
    (mf.comp measurable_snd).mul (mg.comp (measurable_fst.sub measurable_snd))
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with s
    change Integrable (fun k => f s * g (k - s))
    simp_rw [sub_eq_add_neg]
    exact ((measurePreserving_add_right volume (-s)).integrable_comp_of_integrable hg).const_mul (f s)
  · apply (hf.norm.const_mul (∫ k, ‖g k‖)).congr
    filter_upwards with s
    change (∫ k, ‖g k‖) * ‖f s‖ = ∫ k, ‖f s * g (k - s)‖
    simp_rw [norm_mul, sub_eq_add_neg]
    rw [integral_const_mul, integral_add_right_eq_self (fun k => ‖g k‖) (-s), mul_comm]

def ratio (k : X) (i j : Fin d) : ℂ :=
  (k i : ℂ) * (k j : ℂ) / ((‖k‖ ^ 2 : ℝ) : ℂ)

theorem ratio_le (k : X) (i j : Fin d) : ‖ratio k i j‖ ≤ 1 := by
  rw [ratio, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hk : ‖k‖ = 0
  · simp [hk]
  rw [div_le_one (sq_pos_of_ne_zero hk), pow_two]
  exact mul_le_mul (PiLp.norm_apply_le k i) (PiLp.norm_apply_le k j)
    (norm_nonneg _) (norm_nonneg _)

theorem ratio_meas (i j : Fin d) : Measurable (fun k : X => ratio k i j) := by
  have h (l : Fin d) : Measurable (fun k : X => (k l : ℂ)) :=
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj l).continuous).measurable
  exact ((h i).mul (h j)).div
    (Complex.continuous_ofReal.measurable.comp (measurable_id.norm.pow_const 2))

theorem split_weight (n : ℕ) (k s : X) :
    ‖k‖ ^ n ≤ 2 ^ n * (‖s‖ ^ n + ‖k - s‖ ^ n) := by
  have h : ‖k‖ ≤ ‖s‖ + ‖k - s‖ := by
    simpa only [show s + (k - s) = k by abel] using norm_add_le s (k - s)
  rcases le_total ‖s‖ ‖k - s‖ with hl | hr
  · have hh : ‖k‖ ≤ 2 * ‖k - s‖ := by linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) hh n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · have hh : ‖k‖ ≤ 2 * ‖s‖ := by linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) hh n).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- Joint absolute integrability, prior to evaluating either integral. -/
theorem weighted_pair {f g : X → ℂ} (hf : JetAnalysis.Moments f)
    (hg : JetAnalysis.Moments g) (n : ℕ) {a : X → ℂ} (ma : Measurable a)
    (ha : ∀ k, ‖a k‖ ≤ 1) :
    Integrable (fun z : X × X =>
      ‖z.1‖ ^ n • (a z.1 * (f z.2 * g (z.1 - z.2)))) (volume.prod volume) := by
  have mf : Measurable (fun s : X => ‖s‖ ^ n * ‖f s‖) :=
    (measurable_id.norm.pow_const n).mul hf.meas.norm
  have mg : Measurable (fun s : X => ‖s‖ ^ n * ‖g s‖) :=
    (measurable_id.norm.pow_const n).mul hg.meas.norm
  have hl := shear mf hg.meas.norm (hf.absolute n) hg.integrable.norm
  have hr := shear hf.meas.norm mg hf.integrable.norm (hg.absolute n)
  have hm : Measurable (fun z : X × X =>
      ‖z.1‖ ^ n • (a z.1 * (f z.2 * g (z.1 - z.2)))) :=
    (measurable_fst.norm.pow_const n).smul ((ma.comp measurable_fst).mul
      ((hf.meas.comp measurable_snd).mul (hg.meas.comp (measurable_fst.sub measurable_snd))))
  apply ((hl.add hr).const_mul ((2 : ℝ) ^ n)).mono' hm.aestronglyMeasurable
  filter_upwards with z
  rcases z with ⟨k,s⟩
  change ‖‖k‖ ^ n • (a k * (f s * g (k-s)))‖ ≤
    2 ^ n * ((‖s‖ ^ n * ‖f s‖) * ‖g (k-s)‖ + ‖f s‖ * (‖k-s‖ ^ n * ‖g (k-s)‖))
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) n), norm_mul, norm_mul]
  calc
    _ ≤ (2 ^ n * (‖s‖ ^ n + ‖k-s‖ ^ n)) * (‖f s‖ * ‖g (k-s)‖) :=
      mul_le_mul (split_weight n k s)
        (mul_le_of_le_one_left (by positivity) (ha k)) (by positivity) (by positivity)
    _ = _ := by ring

theorem weighted_product {v : Euclidean.Field d} (hv : RegularSlice v)
    (i j : Fin d) (n : ℕ) {a : X → ℂ} (ma : Measurable a) (ha : ∀ k, ‖a k‖ ≤ 1) :
    Integrable (fun k : X => ‖k‖ ^ n • (a k * pairMode v i j k)) := by
  let F := fourierField (Angular.input v hv.finite)
  have hm (l : Fin d) : JetAnalysis.Moments (F l) := JetAnalysis.transform_moments hv l
  apply (weighted_pair (hm i) (hm j) n ma ha).integral_prod_left.congr
  filter_upwards with k
  change (∫ s, ‖k‖ ^ n • (a k * (F i s * F j (k-s)))) = _
  rw [integral_smul, integral_const_mul, pairMode,
    product v hv.finite (fun l => (hm l).integrable)]

end Pairing

theorem pairMoments {v : Euclidean.Field d} (hv : RegularSlice v) (i j : Fin d) (n : ℕ) :
    Integrable (fun k => ‖k‖ ^ n • pairMode v i j k) := by
  simpa only [one_mul] using Pairing.weighted_product hv i j n
    (a := fun _ => 1) measurable_const (fun _ => by simp)

theorem pressureMoments {v : Euclidean.Field d} (hv : RegularSlice v) (n : ℕ) :
    Integrable (fun k => ‖k‖ ^ n • pressureModes v k) := by
  simp only [pressureModes, smul_neg, Finset.smul_sum]
  exact (integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ =>
      Pairing.weighted_product hv i j n (Pairing.ratio_meas i j)
        (fun k => Pairing.ratio_le k i j)))).neg

end MMSMPhysical.LocalNative.Deterministic.PW
end
