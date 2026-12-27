import MMSMPhysical.LocalNative.Deterministic.PW.Spine.AngularPressure
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.PressureMoments
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Convolution
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Jets
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.RawProduct

/-!
P18 and W06. At order d+2 each coordinate is in L¹ by the same
Cauchy–Schwarz estimate used for evaluation. The bounded pressure
multiplier can be inserted directly in the double integral.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace FourierTransform ComplexConjugate Real
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 160000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open AttackOnStokes.Bridges.EuclideanSobolev
variable {d : ℕ}
local notation "X" => Space d
local notation "V" => Chart.X (angular d)

namespace Quadratic
open AngularEvaluation Pairing

def input (i : Fin d) (x : V) (k : X) : ℂ := kernel d k * coord i x k

theorem meas (i : Fin d) (x : V) : Measurable (input i x) :=
  (Lp.stronglyMeasurable (kernel d)).measurable.mul
    (Lp.stronglyMeasurable (coord i x)).measurable

theorem mem (i : Fin d) (x : V) : Integrable (input i x) :=
  (Lp.memLp (kernel d)).integrable_mul (Lp.memLp (coord i x))

theorem cauchy (a b : Scalar d) :
    (∫ s, ‖a s * b s‖) ≤ ‖a‖ * ‖b‖ := by
  let N (u : Scalar d) : Lp ℝ 2 (volume : Measure X) := (Lp.memLp u).norm.toLp (fun s => ‖u s‖)
  have he (u : Scalar d) : ∀ᵐ s ∂volume, N u s = ‖u s‖ := (Lp.memLp u).norm.coeFn_toLp
  have hn (u : Scalar d) : ‖N u‖ ≤ ‖u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he u] with s h
    rw [h,norm_norm]
  calc
    _ = ⟪N a,N b⟫_ℝ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [he a,he b] with s ha hb
      simp [ha,hb,RCLike.inner_apply,mul_comm]
    _ ≤ ‖N a‖ * ‖N b‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ _ := mul_le_mul (hn a) (hn b) (norm_nonneg _) (norm_nonneg _)

def cost (i : Fin d) := ‖kernel d‖ * ‖coord i‖

theorem estimate (i : Fin d) (x : V) : (∫ s, ‖input i x s‖) ≤ cost i * ‖x‖ := by
  refine (cauchy (kernel d) (coord i x)).trans ?_
  rw [cost,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((coord i).le_opNorm x) (norm_nonneg _)

theorem decode (i : Fin d) {x : V} (hx : x ∈ (angular d).smoothCore) :
    input i ((angular d).higher (d+2) x) =ᵐ[volume] Cycles.raw x i := by
  filter_upwards [(kernel_mem d).coeFn_toLp, coord_ae i ((angular d).higher (d+2) x),
    (Cycles.toAngular d).quasiMeasurePreserving.ae
      (higher_spec (angular d) hx (d+2))] with k hk hc hh
  let q := (2 * π) • k
  let b := (angular d).bessel q
  have hn : ((b ^ (d+2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos ((angular d).bessel_pos q) (d+2)).ne'
  change kernel d k = (factor k : ℂ) at hk
  change ((angular d).higher (d+2) x).val q = b ^ (d+2) • x.val q at hh
  rw [input,hk,hc,hh]
  change (((b ^ (d+2))⁻¹ * (Real.sqrt (b ^ d))⁻¹ : ℝ) : ℂ) *
    (b ^ (d+2) • x.val q) i = ((Real.sqrt (b ^ d))⁻¹ • x.val q) i
  simp only [PiLp.smul_apply,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_inv]
  rw [mul_comm _ ((Real.sqrt (b ^ d) : ℂ)⁻¹),mul_assoc,← mul_assoc _ (((b ^ (d+2) : ℝ) : ℂ)) _,
    inv_mul_cancel₀ hn,one_mul]

def major (i j : Fin d) (x y : V) (z : X × X) :=
  ‖input i x z.2‖ * ‖input j y (z.1-z.2)‖

def integrand (i j : Fin d) (x y : V) (z : X × X) :=
  Pairing.ratio z.1 i j * (input i x z.2 * input j y (z.1-z.2))

theorem major_mem (i j : Fin d) (x y : V) :
    Integrable (major i j x y) (volume.prod volume) :=
  shear (meas i x).norm (meas j y).norm (mem i x).norm (mem j y).norm

theorem dominated (i j : Fin d) (x y : V) (z : X × X) :
    ‖integrand i j x y z‖ ≤ major i j x y z := by
  rw [integrand,norm_mul,norm_mul]
  exact mul_le_of_le_one_left (by positivity) (Pairing.ratio_le z.1 i j)

theorem integrable (i j : Fin d) (x y : V) :
    Integrable (integrand i j x y) (volume.prod volume) := by
  have hr : Measurable (fun z : X × X => Pairing.ratio z.1 i j) :=
    (Pairing.ratio_meas i j).comp measurable_fst
  exact (major_mem i j x y).mono'
    (hr.mul (((meas i x).comp measurable_snd).mul
      ((meas j y).comp (measurable_fst.sub measurable_snd)))).aestronglyMeasurable
    (.of_forall (dominated i j x y))

def value (i j : Fin d) (x y : V) :=
  Complex.reCLM (∫ z, integrand i j x y z ∂volume.prod volume)

theorem value_le (i j : Fin d) (x y : V) :
    ‖value i j x y‖ ≤ (‖Complex.reCLM‖ * cost i * cost j) * ‖x‖ * ‖y‖ := by
  have he : (∫ z, major i j x y z ∂volume.prod volume) =
      (∫ s, ‖input i x s‖) * (∫ t, ‖input j y t‖) := by
    rw [integral_prod_symm _ (major_mem i j x y),← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with s
    change (∫ k, ‖input i x s‖ * ‖input j y (k-s)‖) = _
    rw [integral_const_mul]
    simp only [sub_eq_add_neg]
    rw [integral_add_right_eq_self (fun t => ‖input j y t‖) (-s)]
  have hb : ‖∫ z, integrand i j x y z ∂volume.prod volume‖ ≤
      cost i * ‖x‖ * (cost j * ‖y‖) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono (integrable i j x y).norm (major_mem i j x y)
      (dominated i j x y)).trans ?_
    rw [he]
    exact mul_le_mul (estimate i x) (estimate j y) (integral_nonneg (fun _ => norm_nonneg _))
      (mul_nonneg (mul_nonneg (norm_nonneg (kernel d)) (coord i).opNorm_nonneg) (norm_nonneg x))
  refine (Complex.reCLM.le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left hb Complex.reCLM.opNorm_nonneg).trans (le_of_eq ?_))
  ring

theorem combine (i : Fin d) (c : ℝ) (x u : V) :
    ∀ᵐ s ∂volume, input i (c • x + u) s = c • input i x s + input i u s := by
  filter_upwards [Lp.coeFn_add (c • coord i x) (coord i u), Lp.coeFn_smul c (coord i x)]
    with s ha hs
  simp only [input,map_add,map_smul,ha,Pi.add_apply,hs,Pi.smul_apply,Complex.real_smul]
  ring

theorem integrate (i j : Fin d) (c : ℝ) (a b x y u v : V)
    (ht : ∀ k, ∀ᵐ s ∂volume, integrand i j a b (k,s) =
      c • integrand i j x y (k,s) + integrand i j u v (k,s)) :
    value i j a b = c • value i j x y + value i j u v := by
  have hs : Integrable (fun z => c • integrand i j x y z) (volume.prod volume) :=
    (integrable i j x y).fun_smul c
  have hsum : Integrable (fun z => c • integrand i j x y z + integrand i j u v z)
      (volume.prod volume) := hs.add (integrable i j u v)
  unfold value
  rw [← map_smul Complex.reCLM c, ← map_add Complex.reCLM,
    ← integral_smul c (integrand i j x y),
    ← integral_add hs (integrable i j u v)]
  apply congrArg Complex.reCLM
  rw [integral_prod _ (integrable i j a b), integral_prod _ hsum]
  apply integral_congr_ae
  exact .of_forall fun k => integral_congr_ae (ht k)

theorem left (i j : Fin d) (c : ℝ) (x u y : V) :
    value i j (c • x + u) y = c • value i j x y + value i j u y := by
  apply integrate
  intro k
  filter_upwards [combine i c x u] with s h
  simp only [integrand,h,Complex.real_smul]
  ring

theorem right (i j : Fin d) (c : ℝ) (x y v : V) :
    value i j x (c • y + v) = c • value i j x y + value i j x v := by
  apply integrate
  intro k
  filter_upwards [(reflect_preserving k).quasiMeasurePreserving.ae (combine j c y v)] with s h
  change input j (c • y + v) (k-s) = c • input j y (k-s) + input j v (k-s) at h
  simp only [integrand,h,Complex.real_smul]
  ring

private def linearize {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (f : V → Y) (h : ∀ (c : ℝ) x y, f (c • x + y) = c • f x + f y) :
    V →ₗ[ℝ] Y where
  toFun := f
  map_add' x y := by simpa only [one_smul] using h 1 x y
  map_smul' c x := by
    have hz : f 0 = 0 := by
      have hh := h 1 0 0
      simp only [one_smul, zero_add] at hh
      exact (add_left_cancel ((add_zero (f 0)).trans hh)).symm
    simpa only [add_zero,hz,RingHom.id_apply] using h c x 0

def operator (i j : Fin d) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  let L := fun x : V => linearize (d := d) (value i j x) (fun c y v => right i j c x y v)
  linearize (d := d) L (by
    intro c x u
    apply LinearMap.ext
    intro y
    exact left i j c x u y)

def term (i j : Fin d) : V →L[ℝ] V →L[ℝ] ℝ :=
  (operator i j).mkContinuous₂ (‖Complex.reCLM‖ * cost i * cost j) (value_le i j)

theorem inner_eq (hd : 2 ≤ d) {x : V} (hx : x ∈ (angular d).smoothCore)
    (i j : Fin d) (k : X) :
    (∫ s, integrand i j ((angular d).higher (d+2) x) ((angular d).higher (d+2) x) (k,s)) =
      Pairing.ratio k i j * pairMode (wholeVelocity x) i j k := by
  rw [raw_product hd hx,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [decode i hx,(reflect_preserving k).quasiMeasurePreserving.ae (decode j hx)]
    with s hs ht
  change input j ((angular d).higher (d+2) x) (k-s) = Cycles.raw x j (k-s) at ht
  simp only [integrand,hs,ht]

end Quadratic

open Quadratic Pairing

theorem angularQuadratic (hd : 2 ≤ d) : AngularQuadratic d := by
  refine ⟨d+2,-∑ i : Fin d, ∑ j : Fin d, term i j,?_⟩
  intro x hx
  let y := (angular d).higher (d+2) x
  let F (i j : Fin d) (k : X) := Pairing.ratio k i j * pairMode (wholeVelocity x) i j k
  have hi (i j : Fin d) : Integrable (F i j) :=
    (Quadratic.integrable i j y y).integral_prod_left.congr
      (.of_forall (Quadratic.inner_eq hd hx i j))
  have he (i j : Fin d) : term i j y y = Complex.reCLM (∫ k, F i j k) := by
    change Quadratic.value i j y y = _
    rw [Quadratic.value,integral_prod _ (Quadratic.integrable i j y y)]
    exact congrArg Complex.reCLM (integral_congr_ae (.of_forall (Quadratic.inner_eq hd hx i j)))
  have hp : wholeQ x 0 = -(∑ i : Fin d, ∑ j : Fin d, Complex.reCLM (∫ k, F i j k)) := by
    change Complex.reCLM (𝓕⁻ (pressureModes (wholeVelocity x)) 0) = _
    rw [Real.fourierInv_eq']
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, smul_eq_mul, one_mul]
    change Complex.reCLM (∫ k, -(∑ i, ∑ j, F i j k)) = _
    rw [integral_neg,integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hi i j))]
    have hs (i : Fin d) : (∫ k, ∑ j, F i j k) = ∑ j, ∫ k, F i j k :=
      integral_finsetSum Finset.univ (fun j _ => hi i j)
    simp_rw [hs]
    simp only [map_neg,map_sum]
  change -((∑ i : Fin d, ∑ j : Fin d, term i j) y y) = wholeQ x 0
  simp only [ContinuousLinearMap.sum_apply,he,hp]

end MMSMPhysical.LocalNative.Deterministic.PW
end
