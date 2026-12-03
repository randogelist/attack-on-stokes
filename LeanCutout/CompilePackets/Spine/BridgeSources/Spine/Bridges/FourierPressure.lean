import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Function.L2Space
import Spine.Bridges.LongitudinalPressure

namespace AttackOnStokes.Bridges.FourierPressure

open InnerProductSpace MeasureTheory
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

noncomputable def direction (k : E) := ((‖k‖⁻¹ : ℝ) : ℂ) • k
noncomputable def leray (k : E) : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E - rankOne ℂ (direction k) (direction k)
noncomputable def pressure (k : E) (tensor : E →L[ℂ] E) : ℂ :=
  -⟪direction k,tensor (direction k)⟫_ℂ
noncomputable def divTensor (k : E) (tensor : E →L[ℂ] E) : E :=
  (2 * Real.pi * Complex.I : ℂ) • tensor k
noncomputable def grad (k : E) (p : ℂ) : E := (2 * Real.pi * Complex.I : ℂ) • p • k

theorem norm_direction (k : E) : ‖direction k‖ ≤ 1 := by
  by_cases hk : k = 0 <;> simp [direction,hk,norm_smul,norm_ne_zero_iff.mpr]

/-- At every Fourier mode, including the zero mode, subtracting the
longitudinal part of div(u ⊗ u) gives its pressure correction. -/
theorem recover (k : E) (A : E →L[ℂ] E) :
    leray k (divTensor k A) = divTensor k A + grad k (pressure k A) := by
  change divTensor k A - ⟪direction k,divTensor k A⟫_ℂ • direction k =
    divTensor k A + grad k (pressure k A)
  simp only [direction,pressure,divTensor,grad,map_smul,inner_smul_left,inner_smul_right,
    Complex.ofReal_inv,Complex.conj_ofReal,map_inv₀,smul_smul]
  exact LongitudinalPressure.recover (fun (c : ℂ) (v : E) => c • v) neg_smul _ _ _ _ _ _

@[simp] theorem pressure_zero (A : E →L[ℂ] E) : pressure 0 A = 0 := by
  simp [pressure,direction]

/-- The order-zero pressure multiplier is uniform in all real
frequencies on either counting or Lebesgue frequency space. -/
theorem norm_pressure_le (k : E) (A : E →L[ℂ] E) : ‖pressure k A‖ ≤ ‖A‖ := by
  rw [pressure,norm_neg]
  calc
    ‖⟪direction k,A (direction k)⟫_ℂ‖ ≤ ‖direction k‖ * ‖A (direction k)‖ := norm_inner_le_norm _ _
    _ ≤ 1 * (‖A‖ * 1) := mul_le_mul (norm_direction _) ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_direction _) (norm_nonneg _))) (norm_nonneg _) zero_le_one
    _ = _ := by rw [mul_one, one_mul]

/-- The pressure estimate lifts to every weighted L² Sobolev norm,
using the actual (measurable) Fourier tensor and frequency map. -/
theorem weighted_pressure_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : Ω → E} {A : Ω → E →L[ℂ] E} {w : Ω → ℝ}
    (hk : StronglyMeasurable k) (hA : StronglyMeasurable A) (hw : StronglyMeasurable w)
    (hprod : MemLp (fun t => w t * ‖A t‖) 2 μ) :
    MemLp (fun t => (w t : ℂ) * pressure (k t) (A t)) 2 μ := by
  have he : StronglyMeasurable (fun t => direction (k t)) :=
    (Complex.continuous_ofReal.comp_stronglyMeasurable hk.norm.measurable.inv.stronglyMeasurable).smul hk
  have ha : StronglyMeasurable (fun t => A t (direction (k t))) :=
    (continuous_fst.clm_apply continuous_snd : Continuous (fun p : (E →L[ℂ] E) × E => p.1 p.2)).comp_stronglyMeasurable (hA.prodMk he)
  have hp : StronglyMeasurable (fun t => pressure (k t) (A t)) := (he.inner ha).neg
  apply hprod.mono ((Complex.continuous_ofReal.comp_stronglyMeasurable hw).mul hp).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  change ‖(w t : ℂ) * pressure (k t) (A t)‖ ≤ ‖w t * ‖A t‖‖
  rw [norm_mul,norm_mul,Complex.norm_real,norm_norm]
  exact mul_le_mul_of_nonneg_left (norm_pressure_le _ _) (norm_nonneg _)

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev CVec (n : ℕ) := EuclideanSpace ℂ (Fin n)

noncomputable def complexify {n : ℕ} (x : Vec n) : CVec n := WithLp.toLp 2 fun i => (x i : ℂ)

/-- Fourier transform of the actual tensor u ⊗ u, with normalized Haar
measure on the torus or Lebesgue measure on space. The position chart
for the torus may be any choice of representatives on a fundamental cell. -/
noncomputable def tensorCoefficient {n : ℕ} {S : Type*} [MeasurableSpace S] (m : Measure S)
    (position : S → Vec n) (u : S → Vec n) (ξ : Vec n) : CVec n →L[ℂ] CVec n :=
  ∫ x, Complex.exp (-(2 * Real.pi * Complex.I) * (inner ℝ ξ (position x) : ℂ)) •
    rankOne ℂ (complexify (u x)) (complexify (u x)) ∂m

/-- The projected equation for the physical tensor is precisely the
unprojected Fourier equation with the normalized scalar pressure. -/
theorem physicalEquation {n : ℕ} {S : Type*} [MeasurableSpace S] (m : Measure S)
    (position : S → Vec n) (u : S → Vec n) (ξ : Vec n) (residual : CVec n)
    (projected : residual + leray (complexify ξ) (divTensor (complexify ξ)
      (tensorCoefficient m position u ξ)) = 0) :
    residual + divTensor (complexify ξ) (tensorCoefficient m position u ξ) +
      grad (complexify ξ) (pressure (complexify ξ) (tensorCoefficient m position u ξ)) = 0 := by
  rwa [recover,← add_assoc] at projected

end AttackOnStokes.Bridges.FourierPressure
