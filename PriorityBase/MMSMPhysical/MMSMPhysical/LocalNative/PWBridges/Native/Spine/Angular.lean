import MMSMPhysical.LocalNative.PWBridges.Spine.Readout
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.AngularForce
import MMSMPhysical.LocalNative.Deterministic.PW.Spine.Quadratic

/-!
The observation in Readout fixes the first Bessel order. The native
angular evaluators act at order d+2. We use both factors in the inverse
weight to obtain the first-order kernel, and apply the native product
formula to its two L¹ inputs. All observations are real-linear.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal ContDiff Topology InnerProductSpace FourierTransform ComplexConjugate Real
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 180000

namespace MMSMPhysical.LocalNative.PWBridges.Native
open Deterministic Deterministic.PW
variable {d : ℕ}

namespace AngularReadout
open AttackOnStokes.Bridges.EuclideanSobolev
open AngularEvaluation (coord coord_ae)

def factor (k : Space d) : ℝ :=
  ((angular d).bessel ((2 * π) • k) ^ 1)⁻¹ *
    (Real.sqrt ((angular d).bessel ((2 * π) • k) ^ d))⁻¹

/-- The squared kernel decays as b^(-(d+2)), including odd dimensions. -/
theorem kernel_mem (d : ℕ) : MemLp (fun k : Space d => (factor k : ℂ)) 2 volume := by
  let q := d + 2
  let invw := fun k : Space d => Real.sqrt ((1 + ‖k‖ ^ 2) ^ (-((q : ℝ) / 2)))
  have hi : MemLp invw 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      (by apply Measurable.aestronglyMeasurable; dsimp [invw]; fun_prop)).mpr
    have hg : (Module.finrank ℝ (Space d) : ℝ) < (q : ℝ) := by
      simp [q, Space] <;> linarith
    apply (integrable_rpow_neg_one_add_norm_sq hg (μ := volume)).congr
    filter_upwards with k
    have hp : 0 ≤ (1 + ‖k‖ ^ 2) ^ (-((q : ℝ) / 2)) :=
      Real.rpow_nonneg (by positivity) _
    simp only [invw, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hp, neg_div]
  have hm : Measurable (fun k : Space d => (factor k : ℂ)) := by
    unfold factor Chart.bessel
    change Measurable (fun k : Space d => (((Real.sqrt (1 + ‖(2 * π) • k‖ ^ 2) ^
      1)⁻¹ * (Real.sqrt (Real.sqrt (1 + ‖(2 * π) • k‖ ^ 2) ^ d))⁻¹ : ℝ) : ℂ))
    fun_prop
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with k
  let b := (angular d).bessel ((2 * π) • k)
  have hb : 1 ≤ b := (angular d).one_le_bessel _
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have h0 : 1 + ‖k‖ ^ 2 ≤ b ^ 2 := by
    rw [show b ^ 2 = weight k from Cycles.bessel_sq k,weight]
    exact add_le_add (le_refl 1) (le_mul_of_one_le_left (sq_nonneg ‖k‖)
      AttackOnStokes.Bridges.FourierScale.one_le_four_pi_sq)
  have h1 : (1 + ‖k‖ ^ 2) ^ ((q : ℝ) / 2) ≤ b ^ q := by
    have h := Real.sqrt_le_sqrt h0
    rw [Real.sqrt_sq hb'.le] at h
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h q
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
      show 1 / 2 * (q : ℝ) = (q : ℝ) / 2 by ring] at hh
    exact hh
  change ‖(((b ^ 1)⁻¹ * (Real.sqrt (b ^ d))⁻¹ : ℝ) : ℂ)‖ ≤
    Real.sqrt ((1 + ‖k‖ ^ 2) ^ (-((q : ℝ) / 2)))
  have he : Real.sqrt (b ^ q) = Real.sqrt (b ^ d) * b := by
    rw [show b ^ q = b ^ d * b ^ 2 from pow_add b d 2,
      Real.sqrt_mul (pow_nonneg hb'.le d), Real.sqrt_sq hb'.le]
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),pow_one,
    Real.rpow_neg (by positivity)]
  have hp : 0 < (1 + ‖k‖ ^ 2) ^ ((q : ℝ) / 2) := by positivity
  have h := Real.sqrt_le_sqrt (inv_anti₀ hp h1)
  rw [Real.sqrt_inv,he,mul_inv_rev] at h
  exact h

def kernel (d : ℕ) : Scalar d := (kernel_mem d).toLp _

def extract (i : Fin d) : (angular d).X →L[ℝ] ℝ :=
  Complex.reCLM.comp (((innerSL ℂ (kernel d)).restrictScalars ℝ).comp (coord i))

theorem cancel (u w v : ℂ) {t : ℂ} (ht : t ≠ 0) :
    (u * (t * v)) * (t⁻¹ * w) = u * (w * v) := by
  calc
    _ = (t * t⁻¹) * (u * (w * v)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ ht,one_mul]

theorem extract_spec (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore)
    (x : Space d) (i : Fin d) :
    extract i (Translation.op (WP d hd) (fun j => x j) ((angular d).higher 1 z)) =
      wholeVelocity z x i := by
  let a := fun j => x j
  let y := Translation.op (WP d hd) a ((angular d).higher 1 z)
  change (inner ℂ (kernel d) (coord i y)).re = (𝓕⁻ (Cycles.raw z i) x).re
  rw [L2.inner_def,Real.fourierInv_eq']
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [(kernel_mem d).coeFn_toLp, coord_ae i y,
    (Cycles.toAngular d).quasiMeasurePreserving.ae
      (Translation.op_ae (WP d hd) a ((angular d).higher 1 z)),
    (Cycles.toAngular d).quasiMeasurePreserving.ae
      (higher_spec (angular d) hz 1)] with k hk hc ho hh
  let q := (2 * π) • k
  let b := (angular d).bessel q
  have hn : ((b ^ 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos ((angular d).bessel_pos q) 1).ne'
  change kernel d k = (factor k : ℂ) at hk
  change y.val q = Translation.χ (angular d) a q • ((angular d).higher 1 z).val q at ho
  change ((angular d).higher 1 z).val q = b ^ 1 • z.val q at hh
  have he : Translation.χ (angular d) a q =
      Complex.exp (((2 * π * inner ℝ k x : ℝ) : ℂ) * Complex.I) := AngularEvaluation.phase x k
  change inner ℂ (kernel d k) (coord i y k) =
    Complex.exp (((2 * π * inner ℝ k x : ℝ) : ℂ) * Complex.I) •
      ((Real.sqrt (b ^ d))⁻¹ • z.val q) i
  rw [hk,hc,ho,hh,he]
  change inner ℂ ((((b ^ 1)⁻¹ * (Real.sqrt (b ^ d))⁻¹ : ℝ) : ℂ))
    _ = _
  rw [RCLike.inner_apply, Complex.conj_ofReal]
  simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv]
  exact cancel _ _ _ hn

def evaluator (d : ℕ) : (angular d).X →L[ℝ] Euclidean.Space d where
  toFun z := WithLp.toLp 2 fun i => extract i z
  map_add' u v := by
    apply PiLp.ext
    intro i
    exact map_add (extract i) u v
  map_smul' c z := by
    apply PiLp.ext
    intro i
    exact map_smul (extract i) c z
  cont := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    (continuous_pi fun i => (extract i).continuous)

theorem evaluator_spec (hd : 2 ≤ d) {z : (angular d).X} (hz : z ∈ (angular d).smoothCore)
    (x : Euclidean.Space d) :
    evaluator d (Translation.op (WP d hd) (fun j => x j) ((angular d).higher 1 z)) =
      wholeVelocity z x := by
  apply PiLp.ext
  exact extract_spec hd hz x

local notation "X" => Space d
local notation "V" => Chart.X (angular d)

def input (i : Fin d) (x : V) (k : X) : ℂ := kernel d k * coord i x k

theorem meas (i : Fin d) (x : V) : Measurable (input i x) :=
  (Lp.stronglyMeasurable (kernel d)).measurable.mul
    (Lp.stronglyMeasurable (coord i x)).measurable

theorem mem (i : Fin d) (x : V) : Integrable (input i x) :=
  (Lp.memLp (kernel d)).integrable_mul (Lp.memLp (coord i x))

def cost (i : Fin d) := ‖kernel d‖ * ‖coord i‖

theorem estimate (i : Fin d) (x : V) : (∫ s, ‖input i x s‖) ≤ cost i * ‖x‖ := by
  refine (Quadratic.cauchy (kernel d) (coord i x)).trans ?_
  rw [cost,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((coord i).le_opNorm x) (norm_nonneg _)

theorem decode (i : Fin d) {x : V} (hx : x ∈ (angular d).smoothCore) :
    input i ((angular d).higher 1 x) =ᵐ[volume] Cycles.raw x i := by
  filter_upwards [(kernel_mem d).coeFn_toLp, coord_ae i ((angular d).higher 1 x),
    (Cycles.toAngular d).quasiMeasurePreserving.ae
      (higher_spec (angular d) hx 1)] with k hk hc hh
  let q := (2 * π) • k
  let b := (angular d).bessel q
  have hn : ((b ^ 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos ((angular d).bessel_pos q) 1).ne'
  change kernel d k = (factor k : ℂ) at hk
  change ((angular d).higher 1 x).val q = b ^ 1 • x.val q at hh
  rw [input,hk,hc,hh]
  change (((b ^ 1)⁻¹ * (Real.sqrt (b ^ d))⁻¹ : ℝ) : ℂ) *
    (b ^ 1 • x.val q) i = ((Real.sqrt (b ^ d))⁻¹ • x.val q) i
  simp only [PiLp.smul_apply,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_inv]
  rw [mul_comm _ ((Real.sqrt (b ^ d) : ℂ)⁻¹),mul_assoc,← mul_assoc _ (((b ^ 1 : ℝ) : ℂ)) _,
    inv_mul_cancel₀ hn,one_mul]

def major (i j : Fin d) (x y : V) (z : X × X) :=
  ‖input i x z.2‖ * ‖input j y (z.1-z.2)‖

def integrand (i j : Fin d) (x y : V) (z : X × X) :=
  Pairing.ratio z.1 i j * (input i x z.2 * input j y (z.1-z.2))

theorem major_mem (i j : Fin d) (x y : V) :
    Integrable (major i j x y) (volume.prod volume) :=
  Pairing.shear (meas i x).norm (meas j y).norm (mem i x).norm (mem j y).norm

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

def linearize {Y : Type} [AddCommGroup Y] [Module ℝ Y]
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
    (∫ s, integrand i j ((angular d).higher 1 x) ((angular d).higher 1 x) (k,s)) =
      Pairing.ratio k i j * pairMode (wholeVelocity x) i j k := by
  rw [raw_product hd hx,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [decode i hx,(reflect_preserving k).quasiMeasurePreserving.ae (decode j hx)]
    with s hs ht
  change input j ((angular d).higher 1 x) (k-s) = Cycles.raw x j (k-s) at ht
  simp only [integrand,hs,ht]

def pressure (d : ℕ) : (angular d).X →L[ℝ] (angular d).X →L[ℝ] ℝ :=
  -∑ i : Fin d, ∑ j : Fin d, term i j

theorem pressure_zero (hd : 2 ≤ d) {x : V} (hx : x ∈ (angular d).smoothCore) :
    pressure d ((angular d).higher 1 x) ((angular d).higher 1 x) = wholeQ x 0 := by
  let y := (angular d).higher 1 x
  let F (i j : Fin d) (k : X) := Pairing.ratio k i j * pairMode (wholeVelocity x) i j k
  have hi (i j : Fin d) : Integrable (F i j) :=
    (AngularReadout.integrable i j y y).integral_prod_left.congr
      (.of_forall (AngularReadout.inner_eq hd hx i j))
  have he (i j : Fin d) : term i j y y = Complex.reCLM (∫ k, F i j k) := by
    change AngularReadout.value i j y y = _
    rw [AngularReadout.value,integral_prod _ (AngularReadout.integrable i j y y)]
    exact congrArg Complex.reCLM (integral_congr_ae (.of_forall (AngularReadout.inner_eq hd hx i j)))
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

theorem pressure_spec (hd : 2 ≤ d) {u : V} (hu : u ∈ (angular d).smoothCore) (x : X) :
    wholeQ u x = pressure d (Observation.observe (WP d hd) u x)
      (Observation.observe (WP d hd) u x) := by
  let a := Orbit.coords d x
  have ht : Translation.op (WP d hd) a u ∈ (angular d).smoothCore :=
    fun n => ⟨_, translate_jet hd hu a n⟩
  have he : (angular d).higher 1 (Translation.op (WP d hd) a u) =
      Observation.observe (WP d hd) u x :=
    (angular d).encode_eq _ _ (translate_jet hd hu a 1)
  exact (translate_pressure hd u x).symm.trans
    ((pressure_zero hd ht).symm.trans (congrArg (fun y => pressure d y y) he))

end AngularReadout

def wholeObs (d : ℕ) (hd : 2 ≤ d) : WholeObservation (WP d hd) where
  ell := AngularReadout.evaluator d
  Q := AngularReadout.pressure d
  velocity := fun _ hu x => (AngularReadout.evaluator_spec hd hu x).symm
  pressure := fun _ hu x => AngularReadout.pressure_spec hd hu x
  div := fun _ hu => Solenoidal.div hd hu

/-- The static rate determines the input y uniquely after one lowering. -/
theorem wholeForce (d : ℕ) (hd : 2 ≤ d) (ν : MMSM.RealViscosity) :
    WholeForce (wholeObs d hd) ν := by
  intro u hu y hy x
  obtain ⟨w, hw, he⟩ := Competitors.static_rate hd ν hu
  have eq : y = (angular d).higher 1 w := by
    apply (angular d).lower_inj
    have hl : (angular d).lower ((angular d).higher 1 w) = w := by
      simpa only [Chart.higher_zero] using Observation.lower_higher hw 0
    rw [hl]
    exact twice_injective (angular d) (hy.trans he.symm)
  rw [eq]
  change (wholeObs d hd).ell (Observation.observe (WP d hd) w x) +
    advect (wholeVelocity u) x + Euclidean.gradient (wholeQ u) x = _
  rw [← (wholeObs d hd).velocity w hw x, native_angularForce hd ν u hu w hw he]
  change ν.val • Euclidean.laplacian (wholeVelocity u) x -
    advect (wholeVelocity u) x - Euclidean.gradient (wholeQ u) x +
    advect (wholeVelocity u) x + Euclidean.gradient (wholeQ u) x = _
  abel

end MMSMPhysical.LocalNative.PWBridges.Native
end
