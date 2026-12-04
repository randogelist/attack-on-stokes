import Spine.Bridges.O5_SobolevLp
import Spine.Bridges.O5_GradientHandoff
import Spine.Bridges.O5_MixedNormLimit

/-! # O5 physical spatial Serrin inequality

Use the original real L² velocity fields and actual weak gradient.
The relative convection density is the finite coordinate contraction
sum_j w_j <g_j,u>. The two native Sobolev estimates give the
exact Serrin exponents. Spatial Holder is the existing scalar
L² product/pairing on the same physical measure.

We use the sufficient constant d*C1*C2. Estimating the finite
sum separately avoids a sharp tensor-contraction constant, which
is unnecessary for the finite-action comparison.

The result includes integrability of the actual convection density.
The time-local cross balance is not assumed to follow from this
spatial estimate. Native verification remains outstanding.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

local instance spatialGradientHolder : ENNReal.HolderTriple 2 2 1 := by
  constructor
  norm_num

section ScalarProduct

variable {A : Type*} [MeasurableSpace A] (μ : Measure A)
variable (p q : ℝ≥0∞) [ENNReal.HolderTriple p q 2]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- Spatial triple Holder for genuine physical representatives.
The existing product and pairing give the ordinary scalar
integral, rather than a new abstract convection functional. -/
theorem physicalScalarTriple_le {f h k : A → ℝ}
    (hf : MemLp f p μ) (hh : MemLp h q μ) (hk : MemLp k 2 μ) :
    (∫ x, f x*h x*k x ∂μ) ≤
      (eLpNorm f p μ).toReal*(eLpNorm h q μ).toReal*
        (eLpNorm k 2 μ).toReal := by
  let F := hf.toLp f
  let H := hh.toLp h
  let K := hk.toLp k
  let V := spaceProduct μ p q F H
  have hV : (fun x => V x) =ᵐ[μ] fun x => F x*H x := by
    simpa only [V,spaceProduct,ContinuousLinearMap.holderL_apply_apply,
      ContinuousLinearMap.mul_apply'] using
      ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder F H :
        ((ContinuousLinearMap.mul ℝ ℝ).holder 2 F H) =ᵐ[μ]
          fun x => (ContinuousLinearMap.mul ℝ ℝ) (F x) (H x))
  have he : spacePair μ V K = ∫ x,f x*h x*k x ∂μ := by
    rw [spacePair,ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hV,hf.coeFn_toLp,hh.coeFn_toLp,hk.coeFn_toLp] with x hx h1 h2 h3
    change V x*K x = f x*h x*k x
    rw [hx,show F x = f x from h1,show H x = h x from h2,
      show K x = k x from h3]
  have hnorm : ‖V‖ ≤ ‖F‖*‖H‖ := by
    have H₀ := (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le
      (r:=2) F H
    change ‖V‖ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖*‖F‖*‖H‖ at H₀
    exact H₀.trans (by
      calc
        _ ≤ 1*‖F‖*‖H‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
            (norm_nonneg F)) (norm_nonneg H)
        _ = _ := by ring)
  rw [← he,spacePair_eq_inner]
  calc
    _ ≤ ‖V‖*‖K‖ := real_inner_le_norm _ _
    _ ≤ ‖F‖*‖H‖*‖K‖ :=
      mul_le_mul_of_nonneg_right hnorm (norm_nonneg K)
    _ = _ := by simp only [F,H,K,Lp.norm_toLp]

end ScalarProduct

/-- Exactly the physical relative convection integrand. The
directional index j contracts w with the derivative in direction j. -/
def relativeConvectionDensity (d : ℕ) (Ω : Domain)
    (u w : Field (model d Ω)) (g : NativeGradientHilbert d Ω)
    (x : Carrier d Ω) : ℝ :=
  ∑ j : Fin d, w x j * ⟪g j x,u x⟫_ℝ

def relativeConvection (d : ℕ) (Ω : Domain)
    (u w : Field (model d Ω)) (g : NativeGradientHilbert d Ω) : ℝ :=
  ∫ x,relativeConvectionDensity d Ω u w g x ∂(model d Ω).μ

private theorem componentConvection_pointwise (d : ℕ) (Ω : Domain)
    (u w : Field (model d Ω)) (g : NativeGradientHilbert d Ω)
    (j : Fin d) (x : Carrier d Ω) :
    |w x j * ⟪g j x,u x⟫_ℝ| ≤ ‖u x‖*‖w x‖*‖g j x‖ := by
  rw [abs_mul]
  have hw : |w x j| ≤ ‖w x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (w x) j
  calc
    _ ≤ ‖w x‖*(‖g j x‖*‖u x‖) :=
      mul_le_mul hw (abs_real_inner_le_norm _ _) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by ring

/-- The spatial Holder estimate with the native vector component
sum, and genuine integrability of that entire sum. -/
theorem physicalConvection_holder (d : ℕ) (hd : 2 ≤ d) (Ω : Domain)
    (u w : Field (model d Ω)) (g : NativeGradientHilbert d Ω)
    (hu : MemLp (fun x => u x) (serrinP d) (model d Ω).μ)
    (hw : MemLp (fun x => w x) (serrinQ d) (model d Ω).μ) :
    Integrable (relativeConvectionDensity d Ω u w g) (model d Ω).μ ∧
      |relativeConvection d Ω u w g| ≤ (d:ℝ)*
        (eLpNorm (fun x => u x) (serrinP d) (model d Ω).μ).toReal*
        (eLpNorm (fun x => w x) (serrinQ d) (model d Ω).μ).toReal*‖g‖ := by
  let μ := (model d Ω).μ
  letI : ENNReal.HolderTriple (serrinP d) (serrinQ d) 2 := serrin_holderTriple d hd
  letI : Fact (1 ≤ serrinP d) := ⟨(serrin_exponents_ge_one d hd).1⟩
  letI : Fact (1 ≤ serrinQ d) := ⟨(serrin_exponents_ge_one d hd).2⟩
  let U := (eLpNorm (fun x => u x) (serrinP d) μ).toReal
  let W := (eLpNorm (fun x => w x) (serrinQ d) μ).toReal
  let f (j : Fin d) (x : Carrier d Ω) := w x j * ⟪g j x,u x⟫_ℝ
  let major (j : Fin d) (x : Carrier d Ω) := ‖u x‖*‖w x‖*‖g j x‖
  have hprod : MemLp (fun x => ‖u x‖*‖w x‖) 2 μ := hw.norm.mul' hu.norm
  have hmajor (j : Fin d) : Integrable (major j) μ :=
    memLp_one_iff_integrable.mp ((g j).memLp.norm.mul' hprod)
  have hf (j : Fin d) : Integrable (f j) μ := by
    apply (hmajor j).mono'
    · unfold f
      exact ((EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable
        w.aestronglyMeasurable).mul ((g j).aestronglyMeasurable.inner u.aestronglyMeasurable)
    · exact Eventually.of_forall fun x => by
        simpa only [f,major,Real.norm_eq_abs] using componentConvection_pointwise d Ω u w g j x
  have hterm (j : Fin d) : |∫ x,f j x ∂μ| ≤ U*W*‖g‖ := by
    calc
      _ ≤ ∫ x,|f j x| ∂μ := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f j)
      _ ≤ ∫ x,major j x ∂μ :=
        integral_mono_ae (hf j).abs (hmajor j)
          (Eventually.of_forall (componentConvection_pointwise d Ω u w g j))
      _ ≤ U*W*‖g j‖ := by
        have H := physicalScalarTriple_le μ (serrinP d) (serrinQ d)
          hu.norm hw.norm (g j).memLp.norm
        rw [eLpNorm_norm,eLpNorm_norm,eLpNorm_norm,← Lp.norm_def] at H
        exact H
      _ ≤ _ := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le g j)
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  refine ⟨integrable_finsetSum _ (fun j _ => hf j),?_⟩
  unfold relativeConvection relativeConvectionDensity
  change |∫ x,∑ j : Fin d,f j x ∂μ| ≤ (d:ℝ)*U*W*‖g‖
  rw [integral_finsetSum _ (fun j _ => hf j)]
  calc
    _ ≤ ∑ j : Fin d,|∫ x,f j x ∂μ| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j => ∫ x,f j x ∂μ)
    _ ≤ ∑ _ : Fin d,U*W*‖g‖ := Finset.sum_le_sum (fun j _ => hterm j)
    _ = _ := by simp <;> ring

/-- The actual weak gradient gives the exact spectral energy of w.
This is the input needed for the half-order energy interpolation. -/
theorem nativeSobolevCharge_two_of_weakGradient (d : ℕ) (Ω : Domain)
    (w : Field (model d Ω)) (g : NativeGradientHilbert d Ω)
    (hg : weakGradient (model d Ω) (fun x => w x) (fun j x => g j x)) :
    nativeSobolevCharge d 2 Ω w = ENNReal.ofReal (‖g‖^2) := by
  have hLp (j : Fin d) : MemLp (fun x => g j x) 2 (model d Ω).μ := (g j).memLp
  have he (j : Fin d) : (hLp j).toLp (fun x => g j x) = g j := by
    apply Lp.ext
    exact (hLp j).coeFn_toLp
  have H := GGH_DIMENSIONAL_GRADIENT_ENERGY d Ω w (fun x => w x)
    (fun j x => g j x) EventuallyEq.rfl hLp hg
  simp_rw [he] at H
  rw [PiLp.norm_sq_eq_of_L2,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  have hs : nativeSobolevCharge d 2 Ω w = gradientSq d Ω w := by cases Ω <;> rfl
  exact hs.trans H

/-- The actual spatial Serrin inequality, for every native real
field u of finite midpoint charge and every relative energy field w
with its genuine weak gradient. The periodic mean condition is
retained on both u and w. No condition on the midpoint of w is used. -/
theorem GGH_DIMENSIONAL_PHYSICAL_SERRIN
    (d : ℕ) (hd : 2 ≤ d) (Ω : Domain) :
    ∃ K : ℝ,0 < K ∧
      ∀ (u w : Field (model d Ω)) (g : NativeGradientHilbert d Ω),
        sobolevZeroMode d Ω u → sobolevZeroMode d Ω w →
        midpoint d Ω u < ⊤ →
        weakGradient (model d Ω) (fun x => w x) (fun j x => g j x) →
        Integrable (relativeConvectionDensity d Ω u w g) (model d Ω).μ ∧
        |relativeConvection d Ω u w g| ≤ K*Real.sqrt (midpoint d Ω u).toReal*
          ‖g‖*Real.sqrt (‖w‖*‖g‖) := by
  obtain ⟨C₁,C₂,hC₁,hC₂,embedMid,embedHalf⟩ := GGH_DIMENSIONAL_SERRIN_LP d hd Ω
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨(d:ℝ)*C₁*C₂,by positivity,?_⟩
  intro u w g hu0 hw0 hmid hg
  have hE := nativeSobolevCharge_two_of_weakGradient d Ω w g hg
  obtain ⟨hu,huBound⟩ := embedMid u hu0 hmid
  obtain ⟨hw,hwBound⟩ := embedHalf w hw0 (by rw [hE]; exact ENNReal.ofReal_lt_top)
  have hnorm : Real.sqrt (nativeSobolevCharge d 2 Ω w).toReal = ‖g‖ := by
    rw [hE,ENNReal.toReal_ofReal (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm] at hwBound
  obtain ⟨hint,hholder⟩ := physicalConvection_holder d hd Ω u w g hu hw
  refine ⟨hint,?_⟩
  have hU := ENNReal.toReal_mono ENNReal.ofReal_ne_top huBound
  have hW := ENNReal.toReal_mono ENNReal.ofReal_ne_top hwBound
  rw [ENNReal.toReal_ofReal (by positivity)] at hU hW
  calc
    _ ≤ (d:ℝ)*(eLpNorm (fun x => u x) (serrinP d) (model d Ω).μ).toReal*
        (eLpNorm (fun x => w x) (serrinQ d) (model d Ω).μ).toReal*‖g‖ := hholder
    _ ≤ (d:ℝ)*(C₁*Real.sqrt (midpoint d Ω u).toReal)*
        (C₂*Real.sqrt (‖w‖*‖g‖))*‖g‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hU hd0.le) hW
          ENNReal.toReal_nonneg (by positivity)) (norm_nonneg _)
    _ = _ := by ring

#check @physicalScalarTriple_le
#check @physicalConvection_holder
#check @nativeSobolevCharge_two_of_weakGradient
#check @GGH_DIMENSIONAL_PHYSICAL_SERRIN

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
