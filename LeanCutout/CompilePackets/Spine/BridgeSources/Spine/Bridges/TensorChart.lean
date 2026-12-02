import Spine.Bridges.FluxMatrix
namespace AttackOnStokes.Bridges.TensorChart
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {α V U : Type*} [MeasurableSpace α] [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Joint finite-energy descent of a pointwise bilinear kernel on data. -/
structure Kernel (μ : Measure α) (w : α → ℝ) (U V : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  q : U → U → α → V
  meas : Measurable w
  measQ : ∀ a b : U, AEStronglyMeasurable (q a b) μ
  C : ℝ≥0∞
  finite : C ≠ ⊤
  bound : ∀ a b, eLpNorm (fun x => w x • q a b x) 2 μ^2 ≤ C*‖a‖ₑ^2*‖b‖ₑ^2
  addL : ∀ a b c x, q (a+b) c x=q a c x+q b c x
  addR : ∀ a b c x, q a (b+c) x=q a b x+q a c x
  smulL : ∀ (c : ℝ) a b x, q (c • a) b x=c • q a b x
  smulR : ∀ (c : ℝ) a b x, q a (c • b) x=c • q a b x

variable {μ : Measure α} {w : α → ℝ} (K : Kernel μ w U V)
private theorem mem (a b : U) : MemLp (fun x => w x • K.q a b x) 2 μ := by
  refine ⟨K.meas.aestronglyMeasurable.smul (K.measQ a b),?_⟩
  have B := K.bound a b
  have finite : K.C * ‖a‖ₑ^2 * ‖b‖ₑ^2 ≠ ⊤ := by have := K.finite; finiteness
  by_contra! hi
  rw [top_unique hi] at B
  exact finite (top_unique (by simpa using B))

private def value (a b : U) : Lp V 2 μ := (mem K a b).toLp _

private def linear : U →ₗ[ℝ] U →ₗ[ℝ] Lp V 2 μ :=
  LinearMap.mk₂ ℝ (value K)
    (fun a b c => by
      apply Lp.ext
      filter_upwards [(mem K (a+b) c).coeFn_toLp,(mem K a c).coeFn_toLp,(mem K b c).coeFn_toLp,Lp.coeFn_add (value K a c) (value K b c)] with x he ha hb hs
      rw [hs]; change value K (a+b) c x = value K a c x + value K b c x
      exact he.trans ((congrArg (fun z => w x • z) (K.addL a b c x)).trans ((smul_add _ _ _).trans (congrArg₂ (·+·) ha.symm hb.symm))))
    (fun c a b => by
      apply Lp.ext
      filter_upwards [(mem K (c • a) b).coeFn_toLp,(mem K a b).coeFn_toLp,Lp.coeFn_smul c (value K a b)] with x he ha hs
      rw [hs]; exact he.trans ((congrArg (fun z => w x • z) (K.smulL c a b x)).trans ((smul_comm (w x) c _).trans (congrArg (c • ·) ha.symm))))
    (fun a b c => by
      apply Lp.ext
      filter_upwards [(mem K a (b+c)).coeFn_toLp,(mem K a b).coeFn_toLp,(mem K a c).coeFn_toLp,Lp.coeFn_add (value K a b) (value K a c)] with x he ha hb hs
      rw [hs]; change value K a (b+c) x = value K a b x + value K a c x
      exact he.trans ((congrArg (fun z => w x • z) (K.addR a b c x)).trans ((smul_add _ _ _).trans (congrArg₂ (·+·) ha.symm hb.symm))))
    (fun c a b => by
      apply Lp.ext
      filter_upwards [(mem K a (c • b)).coeFn_toLp,(mem K a b).coeFn_toLp,Lp.coeFn_smul c (value K a b)] with x he ha hs
      rw [hs]; exact he.trans ((congrArg (fun z => w x • z) (K.smulR c a b x)).trans ((smul_comm (w x) c _).trans (congrArg (c • ·) ha.symm))))

private theorem estimate (a b : U) : ‖linear K a b‖ ≤ Real.sqrt K.C.toReal*‖a‖*‖b‖ := by
  have B := K.bound a b
  rw [← Lp.enorm_toLp (mem K a b)] at B
  have hfin : K.C*‖a‖ₑ^2*‖b‖ₑ^2 ≠ ⊤ := by have := K.finite; finiteness
  have B' := ENNReal.toReal_mono hfin B
  simp only [ENNReal.toReal_pow,ENNReal.toReal_mul,toReal_enorm] at B'
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]; exact B'

def bilinear : U →L[ℝ] U →L[ℝ] Lp V 2 μ := (linear K).mkContinuous₂ (Real.sqrt K.C.toReal) (estimate K)
theorem rep (a b : U) : ∀ᵐ x ∂μ, bilinear K a b x=w x • K.q a b x := (mem K a b).coeFn_toLp
theorem norm_le (a b : U) : ‖bilinear K a b‖ ≤ Real.sqrt K.C.toReal*‖a‖*‖b‖ := estimate K a b

#print axioms rep
end
end AttackOnStokes.Bridges.TensorChart