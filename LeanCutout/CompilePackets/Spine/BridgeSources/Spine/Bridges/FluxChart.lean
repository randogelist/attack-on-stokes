import Spine.Bridges.FluxNorm
namespace AttackOnStokes.Bridges.FluxChart
open MeasureTheory Set FourierTrace FluxNorm
open scoped ENNReal ComplexConjugate
noncomputable section
variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)
abbrev H := ↥(solenoidal M)

/-- Inputs needed to descend a raw coefficient formula to the physical chart.
The energy budget bounds the order-r output uniformly on the whole Hilbert product. -/
structure Kernel (r : ℝ) where
  q : H M → H M → α → Velocity d
  meas : ∀ a b, Measurable (q a b)
  admiss : ∀ a b, ∀ᵐ ξ ∂M.μ, (∀ i, q a b (M.reflect ξ) i = conj (q a b ξ i)) ∧ ∑ i, (M.coord ξ i:ℂ)*q a b ξ i=0
  C : ℝ≥0∞
  finite : C ≠ ⊤
  bound : ∀ a b, eLpNorm (weighted M r (q a b)) 2 M.μ^2 ≤ C*‖a‖ₑ^2*‖b‖ₑ^2
  addL : ∀ a b c, q (a+b) c =ᵐ[M.μ] q a c+q b c
  addR : ∀ a b c, q a (b+c) =ᵐ[M.μ] q a b+q a c
  smulL : ∀ (c : ℝ) a b, q (c • a) b =ᵐ[M.μ] c • q a b
  smulR : ∀ (c : ℝ) a b, q a (c • b) =ᵐ[M.μ] c • q a b

variable {M} {r : ℝ} (K : Kernel M r)
private theorem mem (a b : H M) : MemLp (weighted M r (K.q a b)) 2 M.μ := by
  refine ⟨((M.meas.pow measurable_const).smul (K.meas a b)).aestronglyMeasurable,?_⟩
  have B := K.bound a b
  have finite : K.C * ‖a‖ₑ^2 * ‖b‖ₑ^2 ≠ ⊤ := by have := K.finite; finiteness
  by_contra! hi
  rw [top_unique hi] at B
  exact finite (top_unique (by simpa using B))

private theorem exists_raw (a b : H M) : ∃ z : H M, coefficients M r z =ᵐ[M.μ] K.q a b :=
  of_coefficients M r _ (mem K a b) (K.admiss a b)

private def value (a b : H M) := (exists_raw K a b).choose
private theorem rep (a b : H M) : coefficients M r (value K a b) =ᵐ[M.μ] K.q a b := (exists_raw K a b).choose_spec

private theorem eq_of_raw {x y : H M} (h : coefficients M r x =ᵐ[M.μ] coefficients M r y) : x=y := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [h] with ξ he
  rw [← weighted_raw M r x ξ,← weighted_raw M r y ξ]
  exact congrArg (fun z : Velocity d => M.m ξ^(r/2) • z) he

private def linear : H M →ₗ[ℝ] H M →ₗ[ℝ] H M :=
  LinearMap.mk₂ ℝ (value K)
    (fun a b c => eq_of_raw <| ((rep K _ _).trans (K.addL a b c)).trans <|
      (((rep K a c).add (rep K b c)).symm.trans (raw_add M r _ _).symm))
    (fun c a b => eq_of_raw <| ((rep K _ _).trans (K.smulL c a b)).trans <|
      (((rep K a b).const_smul c).symm.trans (raw_smul M r c _).symm))
    (fun a b c => eq_of_raw <| ((rep K _ _).trans (K.addR a b c)).trans <|
      (((rep K a b).add (rep K a c)).symm.trans (raw_add M r _ _).symm))
    (fun c a b => eq_of_raw <| ((rep K _ _).trans (K.smulR c a b)).trans <|
      (((rep K a b).const_smul c).symm.trans (raw_smul M r c _).symm))

private theorem estimate (a b : H M) : ‖linear K a b‖ ≤ Real.sqrt K.C.toReal*‖a‖*‖b‖ := by
  let z := value K a b
  have hz : (fun ξ => z.1 ξ) =ᵐ[M.μ] weighted M r (K.q a b) := by
    filter_upwards [rep K a b] with ξ he
    rw [← weighted_raw M r z ξ]; exact congrArg (fun v : Velocity d => M.m ξ^(r/2) • v) he
  have B := K.bound a b
  rw [← eLpNorm_congr_ae hz,← Lp.enorm_def] at B
  have hfin : K.C*‖a‖ₑ^2*‖b‖ₑ^2 ≠ ⊤ := by have := K.finite; finiteness
  have B' := ENNReal.toReal_mono hfin B
  simp only [ENNReal.toReal_pow,ENNReal.toReal_mul,toReal_enorm] at B'
  change ‖z.1‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]; exact B'

def bilinear : H M →L[ℝ] H M →L[ℝ] H M := (linear K).mkContinuous₂ (Real.sqrt K.C.toReal) (estimate K)

theorem bilinear_raw (a b : H M) : coefficients M r (bilinear K a b) =ᵐ[M.μ] K.q a b := rep K a b

theorem norm_le (a b : H M) : ‖bilinear K a b‖ ≤ Real.sqrt K.C.toReal*‖a‖*‖b‖ := estimate K a b

#print axioms bilinear_raw
#print axioms norm_le
end
end AttackOnStokes.Bridges.FluxChart