import MMSMPhysical.TotalAction.Compact.Spine.Fixed
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! BX42. Total coordinate maps into the two fixed real cores.
The hypotheses on valid slices refer only to unlifted Fourier data.
The Euclidean representative is repaired on a null set before passage to L². -/

noncomputable section
open Set Filter Topology MeasureTheory BTierLeanTreeMirror MMSMQuantumExclusion ModifiedNSE
open scoped RealInnerProductSpace BigOperators ENNReal ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact

/-- A squared symbol in the calculus is bounded by a single integer power.
The exponent of a product is the sum of the two exponents. -/
theorem Radial.square_bound {m : ℝ → ℝ} (hm : Radial m) :
    ∃ n : ℕ, ∀ r : ℝ, m r ^ 2 ≤ |r| ^ n := by
  induction hm with
  | one => exact ⟨0, by intro r; simp⟩
  | power j =>
    refine ⟨j * 2, fun r => ?_⟩
    rw [pow_mul] <;> exact le_rfl
  | high b =>
    refine ⟨0, fun r => ?_⟩
    by_cases h : b < |r| <;> simp [h]
  | ball j b =>
    refine ⟨j, fun r => ?_⟩
    change (if |r| ≤ b then Real.sqrt (|r| ^ j) else 0) ^ 2 ≤ |r| ^ j
    by_cases h : |r| ≤ b
    · rw [if_pos h]
      exact (Real.sq_sqrt (pow_nonneg (abs_nonneg r) j)).le
    · rw [if_neg h, zero_pow (by decide : 2 ≠ 0)]
      exact pow_nonneg (abs_nonneg _) _
  | prod _ _ ih ik =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := ik
    refine ⟨i+j, fun r => ?_⟩
    rw [mul_pow,pow_add]
    exact mul_le_mul (hi r) (hj r) (sq_nonneg _) (pow_nonneg (abs_nonneg _) _)

namespace Frequencies

variable {X : Type} [MeasurableSpace X] [Zero X] [Neg X] {d : ℕ}
    (a : Frequencies X d) (g : X → Components d)

theorem weighted_of_moments (hg : AEStronglyMeasurable g a.σ)
    (mom : ∀ n : ℕ, HasFiniteIntegral (fun x => |a.ω x| ^ n * ‖g x‖ ^ 2) a.σ)
    (m : Weight) : MemLp (a.scale m g) 2 a.σ := by
  have hm : AEStronglyMeasurable (a.scale m g) a.σ :=
    (m.property.measurable.comp a.measurable).aestronglyMeasurable.smul hg
  obtain ⟨n,hn⟩ := m.property.square_bound
  apply (memLp_two_iff_integrable_sq_norm hm).2
  refine ⟨hm.norm.pow 2, (mom n).mono_nonneg (Eventually.of_forall fun x => sq_nonneg _) ?_⟩
  refine Eventually.of_forall fun x => ?_
  simp only [scale,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (hn (a.ω x)) (sq_nonneg _)

theorem mem_of_regular (hg : a.Regular g) : MemLp g 2 a.σ := by
  have he : a.scale Weight.unit g = g := by
    funext x
    exact one_smul ℝ (g x)
  exact he ▸ hg.weighted Weight.unit

def pack (hg : a.Regular g) : ↥(a.core) :=
  let hv := a.mem_of_regular g hg
  ⟨hv.toLp g, g, hv.coeFn_toLp, hg⟩

theorem pack_ae (hg : a.Regular g) : ⇑(a.pack g hg).val =ᵐ[a.σ] g :=
  (a.mem_of_regular g hg).coeFn_toLp

end Frequencies

namespace Fixed

variable {d : ℕ}

def torusRaw (f : Physical.Field d) (k : Mode d) : Components d :=
  WithLp.toLp 2 (Physical.coeff f k)

structure TorusOK (f : Physical.Field d) : Prop where
  zero : torusRaw f 0 = 0
  real : ∀ k j, Physical.coeff f (-k) j = conj (Physical.coeff f k j)
  perp : ∀ k, ∑ j, ((lattice d).κ k j : ℂ) * Physical.coeff f k j = 0
  moments : ∀ n : ℕ, Summable (fun k => |(lattice d).ω k| ^ n * ‖torusRaw f k‖ ^ 2)

theorem TorusOK.regular {f : Physical.Field d} (h : TorusOK f) :
    (lattice d).Regular (torusRaw f) := by
  refine ⟨h.zero, h.real, h.perp, (lattice d).weighted_of_moments (torusRaw f)
    (measurable_of_countable _).aestronglyMeasurable ?_⟩
  intro n
  have hi : Integrable (fun k => |(lattice d).ω k| ^ n * ‖torusRaw f k‖ ^ 2)
      Measure.count := integrable_count_iff.mpr (h.moments n).norm
  exact hi.hasFiniteIntegral

def torusLift (f : Physical.Field d) : T d := by
  classical
  exact if h : TorusOK f then (lattice d).pack (torusRaw f) h.regular else 0

theorem torusLift_coeff (f : Physical.Field d) (h : TorusOK f) :
    ∀ k j, (torusLift f).val k j = Physical.coeff f k j := by
  rw [torusLift,dif_pos h]
  have he : ∀ᵐ k ∂Measure.count,
      ((lattice d).pack (torusRaw f) h.regular).val k = torusRaw f k :=
    (lattice d).pack_ae (torusRaw f) h.regular
  intro k j
  exact congrArg (fun z : Components d => z j) (Measure.ae_count_iff.mp he k)

def wholeRaw (f : Euclidean.Field d) (hf : Euclidean.FiniteSlice f)
    (ξ : Euclidean.Space d) : Components d :=
  WithLp.toLp 2 (Euclidean.angularFourier f hf ξ)

structure WholeOK (f : Euclidean.Field d) : Prop where
  finite : Euclidean.FiniteSlice f
  real : ∀ᵐ ξ : Euclidean.Space d ∂volume,
    ∀ j, wholeRaw f finite (-ξ) j = conj (wholeRaw f finite ξ j)
  perp : ∀ᵐ ξ : Euclidean.Space d ∂volume, ∑ j, (ξ j : ℂ) * wholeRaw f finite ξ j = 0
  moments : ∀ n : ℕ, Euclidean.fieldMoment n f < ⊤

theorem wholeRaw_measurable (f : Euclidean.Field d) (hf : Euclidean.FiniteSlice f) :
    Measurable (wholeRaw f hf) := by
  have hm : Measurable (Euclidean.angularFourier f hf) := by
    apply measurable_pi_lambda
    intro j
    let v := Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ
      ((hf j).toLp (Euclidean.vectorComponent f j))
    have hd : Continuous (fun ξ : Euclidean.Space d => (2 * Real.pi)⁻¹ • ξ) :=
      continuous_const_smul (T := Euclidean.Space d) ((2 * Real.pi)⁻¹)
    exact (Lp.stronglyMeasurable v).measurable.comp hd.measurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℂ)).measurable.comp hm

theorem WholeOK.raw_moment {f : Euclidean.Field d} (h : WholeOK f) (n : ℕ) :
    HasFiniteIntegral (fun ξ => |(continuum d).ω ξ| ^ n * ‖wholeRaw f h.finite ξ‖ ^ 2)
      (continuum d).σ := by
  classical
  let a := ENNReal.ofReal (Euclidean.inverseVolumeFactor d)
  let g : Euclidean.Space d → ℝ := fun ξ => |‖ξ‖| ^ n * ‖wholeRaw f h.finite ξ‖ ^ 2
  have hp : (0 : Euclidean.Space d → ℝ) ≤ᵐ[a • volume] g :=
    Eventually.of_forall fun ξ => mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have he : (∫⁻ ξ, ENNReal.ofReal (g ξ) ∂(a • volume)) = Euclidean.fieldMoment n f := by
    rw [lintegral_smul_measure,smul_eq_mul,Euclidean.fieldMoment,dif_pos h.finite,
      Euclidean.spectralMoment]
    apply congrArg (fun z : ℝ≥0∞ => a * z)
    apply lintegral_congr_ae
    refine Eventually.of_forall fun ξ => ?_
    change ENNReal.ofReal (|‖ξ‖| ^ n * ‖wholeRaw f h.finite ξ‖ ^ 2) = _
    rw [abs_of_nonneg (norm_nonneg ξ), ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _),
      EuclideanSpace.norm_sq_eq, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] <;> rfl
  apply (hasFiniteIntegral_iff_ofReal hp).mpr
  rw [he]
  exact h.moments n

/-- Keep exactly the reflection pairs satisfying the three algebraic
constraints. Zero is treated separately from its almost everywhere class. -/
private def admissible (g : Euclidean.Space d → Components d) (ξ : Euclidean.Space d) : Prop :=
  (ξ = 0 → g ξ = 0) ∧ (∀ j, g (-ξ) j = conj (g ξ j)) ∧ ∑ j, (ξ j : ℂ) * g ξ j = 0

private theorem admissible_neg {g : Euclidean.Space d → Components d}
    {ξ : Euclidean.Space d} (h : admissible g ξ) : admissible g (-ξ) := by
  refine ⟨?_,?_,?_⟩
  · intro hn
    have hz : ξ = 0 := neg_eq_zero.mp hn
    rw [hn,← hz]
    exact h.1 hz
  · intro j
    rw [neg_neg,h.2.1]
    simp
  · have hc := congrArg (fun z : ℂ => conj z) h.2.2
    simp only [map_sum,map_mul,Complex.conj_ofReal,map_zero] at hc
    simp only [PiLp.neg_apply,Complex.ofReal_neg,h.2.1,neg_mul,
      Finset.sum_neg_distrib,hc,neg_zero]

private def repair (g : Euclidean.Space d → Components d) (ξ : Euclidean.Space d) :
    Components d := by
  classical
  exact if admissible g ξ then g ξ else 0

private theorem repair_zero (g : Euclidean.Space d → Components d) : repair g 0 = 0 := by
  by_cases h : admissible g 0
  · rw [repair,if_pos h]
    exact h.1 rfl
  · rw [repair,if_neg h]

private theorem repair_real (g : Euclidean.Space d → Components d) (ξ : Euclidean.Space d)
    (j : Fin d) : repair g (-ξ) j = conj (repair g ξ j) := by
  by_cases h : admissible g ξ
  · simp only [repair,if_pos h,if_pos (admissible_neg h),h.2.1]
  · have hn : ¬ admissible g (-ξ) := fun h' => h (by simpa using admissible_neg h')
    simp [repair,h,hn]

private theorem repair_perp (g : Euclidean.Space d → Components d) (ξ : Euclidean.Space d) :
    ∑ j, (ξ j : ℂ) * repair g ξ j = 0 := by
  by_cases h : admissible g ξ
  · simpa only [repair,if_pos h] using h.2.2
  · simp [repair,h]

private theorem WholeOK.repair_ae {f : Euclidean.Field d} (h : WholeOK f) :
    repair (wholeRaw f h.finite) =ᵐ[volume] wholeRaw f h.finite := by
  have hz : ∀ᵐ ξ ∂volume, ξ = 0 → wholeRaw f h.finite ξ = 0 := by
    by_cases hd : d = 0
    · subst d
      refine Eventually.of_forall fun ξ _ => ?_
      exact PiLp.ext (fun i => Fin.elim0 i)
    · letI : Nonempty (Fin d) := ⟨⟨0,Nat.pos_of_ne_zero hd⟩⟩
      filter_upwards [Measure.ae_ne (volume : Measure (Euclidean.Space d)) 0] with ξ hξ
      exact fun he => (hξ he).elim
  filter_upwards [hz,h.real,h.perp] with ξ h₀ h₁ h₂
  have ha : admissible (wholeRaw f h.finite) ξ := ⟨h₀,h₁,h₂⟩
  rw [repair,if_pos ha]

private theorem WholeOK.regular {f : Euclidean.Field d} (h : WholeOK f) :
    (continuum d).Regular (repair (wholeRaw f h.finite)) := by
  let g := wholeRaw f h.finite
  have he : repair g =ᵐ[(continuum d).σ] g :=
    Measure.ae_smul_measure h.repair_ae (ENNReal.ofReal (Euclidean.inverseVolumeFactor d))
  refine ⟨repair_zero g,repair_real g,repair_perp g,
    (continuum d).weighted_of_moments (repair g)
      ((wholeRaw_measurable f h.finite).aestronglyMeasurable.congr he.symm) ?_⟩
  intro n
  refine (h.raw_moment n).mono_nonneg (Eventually.of_forall fun ξ =>
    mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)) ?_
  filter_upwards [he] with ξ hξ
  change |(continuum d).ω ξ| ^ n * ‖repair g ξ‖ ^ 2 ≤ |(continuum d).ω ξ| ^ n * ‖g ξ‖ ^ 2
  rw [hξ]

def wholeLift (f : Euclidean.Field d) : W d := by
  classical
  exact if h : WholeOK f then (continuum d).pack (repair (wholeRaw f h.finite)) h.regular else 0

theorem wholeLift_coeff (f : Euclidean.Field d) (h : WholeOK f) (hf : Euclidean.FiniteSlice f) :
    ∀ᵐ ξ ∂volume, ∀ j, (wholeLift f).val ξ j = Euclidean.angularFourier f hf ξ j := by
  rw [wholeLift,dif_pos h]
  let a := ENNReal.ofReal (Euclidean.inverseVolumeFactor d)
  have ha : a ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by
    unfold Euclidean.inverseVolumeFactor
    positivity)
  have he : ∀ᵐ ξ ∂(a • volume),
      ((continuum d).pack (repair (wholeRaw f h.finite)) h.regular).val ξ =
        repair (wholeRaw f h.finite) ξ :=
    (continuum d).pack_ae (repair (wholeRaw f h.finite)) h.regular
  filter_upwards [(Measure.ae_ennreal_smul_measure_iff ha).mp he,h.repair_ae] with ξ hξ hξ'
  intro j
  exact congrArg (fun z : Components d => z j) (hξ.trans hξ')

private theorem scalar_mass (v : Lp ℂ 2 (volume : Measure (Euclidean.Space d))) :
    (∫ x, ‖v x‖ ^ 2) = ‖v‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using (L2.inner_def (𝕜 := ℝ) v v).symm

/-- The angular measure cancels exactly the Jacobian of the dilation
from angular frequencies to cycles per unit length. -/
private theorem cycles_integral (g : Euclidean.Space d → ℝ) :
    (∫ ξ, g ((2 * Real.pi)⁻¹ • ξ) ∂(continuum d).σ) = ∫ y, g y := by
  change (∫ ξ, g ((2 * Real.pi)⁻¹ • ξ)
    ∂(ENNReal.ofReal (((2 * Real.pi) ^ d)⁻¹) • volume)) = _
  have hr : 0 < 2 * Real.pi := by positivity
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hr.le d)),
    Measure.integral_comp_inv_smul_of_nonneg volume g hr.le, finrank_euclideanSpace_fin,
    smul_smul, inv_mul_cancel₀ (pow_ne_zero d hr.ne'), one_smul]

/-- Parseval for the fixed whole-space lift, with no separate
measurability or physical mass identity assumed. -/
theorem wholeLift_parseval (f : Euclidean.Field d) (h : WholeOK f) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2)).toReal =
      (continuum d).calculus.moment 0 (wholeLift f) := by
  let v := fun j => (h.finite j).toLp (Euclidean.vectorComponent f j)
  let F := Lp.fourierTransformₗᵢ (Euclidean.Space d) ℂ
  let w := fun j => F (v j)
  let p := fun j x => ‖Euclidean.vectorComponent f j x‖ ^ 2
  let q := fun j x => ‖w j x‖ ^ 2
  have hp : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (p j) volume :=
    fun j _ => (memLp_two_iff_integrable_sq_norm (h.finite j).aestronglyMeasurable).mp (h.finite j)
  have hq : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable (q j) volume :=
    fun j _ => (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (w j))).mp
      (Lp.memLp (w j))
  have hphys : (fun x => ‖f x‖ ^ 2) = fun x => ∑ j, p j x := by
    funext x
    simp only [p,Euclidean.vectorComponent,Complex.norm_real,EuclideanSpace.norm_sq_eq]
  have he : ∀ j, (∫ x, p j x) = ∫ x, q j x := by
    intro j
    calc
      _ = ∫ x, ‖v j x‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [(h.finite j).coeFn_toLp] with x hx
        exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx.symm
      _ = ‖v j‖ ^ 2 := scalar_mass (v j)
      _ = ‖w j‖ ^ 2 := by rw [show ‖w j‖ = ‖v j‖ from F.norm_map (v j)]
      _ = _ := (scalar_mass (w j)).symm
  have hnn : (0 : Euclidean.Space d → ℝ) ≤ᵐ[volume] (fun x => ‖f x‖ ^ 2) :=
    Eventually.of_forall fun x => sq_nonneg _
  have hi : Integrable (fun x => ‖f x‖ ^ 2) volume := by
    rw [hphys]
    exact integrable_finsetSum Finset.univ hp
  rw [← integral_eq_lintegral_of_nonneg_ae hnn hi.aestronglyMeasurable,
    hphys,integral_finsetSum Finset.univ hp,(continuum d).moment]
  calc
    _ = ∑ j, ∫ x, q j x := Finset.sum_congr rfl fun j _ => he j
    _ = ∫ x, ∑ j, q j x := (integral_finsetSum Finset.univ hq).symm
    _ = ∫ ξ, ∑ j, q j ((2 * Real.pi)⁻¹ • ξ) ∂(continuum d).σ :=
      (cycles_integral (fun x => ∑ j, q j x)).symm
    _ = _ := by
      apply integral_congr_ae
      have ha : ∀ᵐ ξ ∂(continuum d).σ, ∀ j,
          (wholeLift f).val ξ j = Euclidean.angularFourier f h.finite ξ j :=
        Measure.ae_smul_measure (wholeLift_coeff f h h.finite)
          (ENNReal.ofReal (Euclidean.inverseVolumeFactor d))
      filter_upwards [ha] with ξ hξ
      simp only [pow_zero,one_mul,EuclideanSpace.norm_sq_eq,hξ] <;> rfl

end Fixed
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
