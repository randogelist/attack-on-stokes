import Spine.SunReflectOrderKernel
import Spine.SunKrad
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Prod

/-! Pair the full-period logarithmic quadratic form across a diameter.
The square-integrable kernel and density suffice for all product
integrals, including the sorted competitor. -/

namespace SteklovOdd

open Set Filter MeasureTheory

local notation "μ₊" => volume.restrict (Ioo (0:ℝ) Real.pi)
local notation "μ₀" => volume.restrict (Ico (0:ℝ) (2*Real.pi))

noncomputable def sunPolarPair (A B : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  sunK (z.1-z.2) * (A z.1 * A z.2 + B z.1 * B z.2) +
  sunK (z.1+z.2) * (A z.1 * B z.2 + B z.1 * A z.2)

noncomputable def sunPolarEnergy (A B : ℝ → ℝ) : ℝ :=
  ∫ z, sunPolarPair A B z ∂(μ₊).prod (μ₊)

def SunPolarMax (p : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ,
    sunPolarEnergy (fun x => max (p (x+θ)) (p (-x+θ)))
      (fun x => min (p (x+θ)) (p (-x+θ))) ≤
    sunPolarEnergy (fun x => p (x+θ)) (fun x => p (-x+θ))

private theorem sun_polar_row_sq (x : ℝ) :
    (∫ y, sunK (x-y)^2 ∂μ₀) = ∫ y, sunK y ^ 2 ∂μ₀ := by
  let f (t : ℝ) := sunK t ^ 2
  have hp : Function.Periodic f (2*Real.pi) := by
    intro t
    unfold f
    rw [sunK_periodic t]
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2*Real.pi) f x
  rw [sub_zero, show (∫ y in x-2*Real.pi..x, f y) = ∫ y in (0:ℝ)..2*Real.pi, f y by
    simpa only [sub_add_cancel, zero_add] using hp.intervalIntegral_add_eq (x-2*Real.pi) 0,
    intervalIntegral.integral_of_le Real.two_pi_pos.le,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ← restrict_Ico_eq_restrict_Ioc] at h
  exact h

private theorem sun_polar_KLp {S : Set ℝ} [IsFiniteMeasure (volume.restrict S)]
    (hs : S ⊆ Ico (0:ℝ) (2*Real.pi)) {g : ℝ → ℝ} (hg : Measurable g) :
    MemLp (fun z : ℝ × ℝ => sunK (g z.1-z.2)) 2
      ((volume.restrict S).prod (volume.restrict S)) := by
  let μ := volume.restrict S
  let K (z : ℝ × ℝ) := sunK (g z.1-z.2)
  have hm : Measurable K := sunK_measurable.comp ((hg.comp measurable_fst).sub measurable_snd)
  have hsq : AEStronglyMeasurable (fun z => K z ^ 2) (μ.prod μ) :=
    ((continuous_pow 2).measurable.comp hm).aestronglyMeasurable
  have hi (x : ℝ) : IntegrableOn (fun y => sunK (g x-y) ^ 2) (Ico (0:ℝ) (2*Real.pi)) :=
    (sunK_row_memLp (g x)).integrable_sq
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
    ((integrable_prod_iff hsq).mpr ⟨Eventually.of_forall (fun x => (hi x).mono_set hs), ?_⟩)
  refine (integrable_const (μ := μ) (∫ y, sunK y ^ 2 ∂μ₀)).mono_nonneg
    hsq.norm.integral_prod_right'
    (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _))) ?_
  apply Eventually.of_forall
  intro x
  have hle := setIntegral_mono_set (s := S) (hi x)
    (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall (fun _ hy => hs hy))
  change (∫ y, ‖sunK (g x-y) ^ 2‖ ∂μ) ≤ ∫ y, sunK y ^ 2 ∂μ₀
  have hr (u : ℝ) : ‖u ^ 2‖ = u ^ 2 := Real.norm_of_nonneg (sq_nonneg u)
  simp only [hr]
  exact hle.trans_eq (sun_polar_row_sq (g x))

private theorem sun_polar_tensor {μ : Measure ℝ} [SFinite μ] {A B : ℝ → ℝ}
    (hA : MemLp A 2 μ) (hB : MemLp B 2 μ) :
    MemLp (fun z : ℝ × ℝ => A z.1 * B z.2) 2 (μ.prod μ) := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ => A z.1 * B z.2) (μ.prod μ) :=
    hA.aestronglyMeasurable.comp_fst.mul hB.aestronglyMeasurable.comp_snd
  apply (memLp_two_iff_integrable_sq hm).mpr
  simp only [mul_pow]
  exact hA.integrable_sq.mul_prod hB.integrable_sq

theorem sun_polar_pair_integrable {A B : ℝ → ℝ} (hA : MemLp A 2 μ₊)
    (hB : MemLp B 2 μ₊) : Integrable (sunPolarPair A B) ((μ₊).prod (μ₊)) := by
  have hs : Ioo (0:ℝ) Real.pi ⊆ Ico (0:ℝ) (2*Real.pi) :=
    fun _ hx => ⟨hx.1.le, by linarith only [hx.2, Real.pi_pos]⟩
  have hk := sun_polar_KLp hs (g := fun x => x) measurable_id
  have hl : MemLp (fun z : ℝ × ℝ => sunK (z.1+z.2)) 2 ((μ₊).prod (μ₊)) := by
    have H := sun_polar_KLp hs (g := fun x => -x) measurable_id.neg
    have he (x y : ℝ) : sunK (-x-y) = sunK (x+y) := by
      rw [show -x-y = -(x+y) by ring, sunK_neg]
    simpa only [he] using H
  exact (hk.integrable_mul ((sun_polar_tensor hA hA).add (sun_polar_tensor hB hB))).add
    (hl.integrable_mul ((sun_polar_tensor hA hB).add (sun_polar_tensor hB hA)))

theorem sun_polar_halves {p : ℝ → ℝ} (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 μ₀) (θ : ℝ) :
    MemLp (fun x => p (x+θ)) 2 μ₊ ∧ MemLp (fun x => p (-x+θ)) 2 μ₊ := by
  have hp' : Function.Periodic (fun x => p x ^ 2) (2*Real.pi) := by
    intro x
    change p (x+2*Real.pi) ^ 2 = p x ^ 2
    rw [hp x]
  have hi := (sun_reflect_pair_period hp' hLp.integrable_sq θ).1
  have hA : Measurable (fun x => p (x+θ)) := hm.comp (measurable_id.add measurable_const)
  have hB : Measurable (fun x => p (-x+θ)) := hm.comp (measurable_id.neg.add measurable_const)
  constructor
  · apply (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr
    exact Integrable.mono_nonneg hi ((continuous_pow 2).measurable.comp hA).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => le_add_of_nonneg_right (sq_nonneg _))
  · apply (memLp_two_iff_integrable_sq hB.aestronglyMeasurable).mpr
    exact Integrable.mono_nonneg hi ((continuous_pow 2).measurable.comp hB).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ => le_add_of_nonneg_left (sq_nonneg _))

private theorem sun_polar_sign_pair {A B : ℝ → ℝ} (hA : MemLp A 2 μ₊) (hB : MemLp B 2 μ₊)
    (hmax : sunPolarEnergy (fun x => max (A x) (B x)) (fun x => min (A x) (B x)) ≤
      sunPolarEnergy A B) :
    (∀ᵐ y ∂μ₊, 0 ≤ A y - B y) ∨ (∀ᵐ y ∂μ₊, A y - B y ≤ 0) := by
  let K (x y : ℝ) := sunK (x-y) - sunK (x+y)
  let Δ (x : ℝ) := A x - B x
  let U (x : ℝ) := max (A x) (B x)
  let V (x : ℝ) := min (A x) (B x)
  have hmem : ∀ᵐ x ∂μ₊, x ∈ Ioo (0:ℝ) Real.pi := ae_restrict_mem measurableSet_Ioo
  have hx : ∀ᵐ z ∂(μ₊).prod (μ₊), z.1 ∈ Ioo (0:ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_fst.ae hmem
  have hy : ∀ᵐ z ∂(μ₊).prod (μ₊), z.2 ∈ Ioo (0:ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_snd.ae hmem
  have hne : ∀ᵐ z ∂(μ₊).prod (μ₊), z.1 ≠ z.2 := by
    refine (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ => z.1 ≠ z.2)
      (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr ?_
    exact Eventually.of_forall fun x =>
      ae_restrict_of_ae ((Measure.ae_ne volume x).mono fun _ hy' => Ne.symm hy')
  have hk : ∀ᵐ z ∂(μ₊).prod (μ₊), 0 < K z.1 z.2 := by
    filter_upwards [hx, hy, hne] with z h₁ h₂ h₃
    unfold K
    rw [sunK_sub_add h₁ h₂ h₃]
    exact sunD_pos h₁.1 h₁.2 h₂.1 h₂.2 h₃
  have he : sunPolarGap K Δ = fun z => 2 * (sunPolarPair U V z - sunPolarPair A B z) := by
    funext z
    exact (sunPolar_sort (sunK (z.1-z.2)) (sunK (z.1+z.2))
      (A z.1) (B z.1) (A z.2) (B z.2)).symm
  have h₁ := sun_polar_pair_integrable hA hB
  have h₂ : Integrable (sunPolarPair U V) ((μ₊).prod (μ₊)) :=
    sun_polar_pair_integrable (hA.sup hB) (hA.inf hB)
  apply sunPolar_constant_sign (Δ := Δ) hk
  · rw [he]
    exact (h₂.sub h₁).const_mul 2
  · rw [he, integral_const_mul, integral_sub h₂ h₁]
    exact mul_nonpos_of_nonneg_of_nonpos zero_le_two (sub_nonpos.mpr hmax)

theorem sun_sign_of_polar {p : ℝ → ℝ} (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 μ₀)
    (hmax : SunPolarMax p) : SunReflectionSign p := by
  intro θ
  obtain ⟨hA,hB⟩ := sun_polar_halves hm hp hLp θ
  exact sun_polar_sign_pair hA hB (hmax θ)

/-- The paired expression is the original quadratic form with the two
integration variables folded independently. -/
theorem sun_polar_energy_eq {p : ℝ → ℝ} (hm : Measurable p)
    (hp : Function.Periodic p (2*Real.pi)) (hLp : MemLp p 2 μ₀) (θ : ℝ) :
    sunPolarEnergy (fun x => p (x+θ)) (fun x => p (-x+θ)) =
      ∫ x, p x * (∫ y, sunK (x-y) * p y ∂μ₀) ∂μ₀ := by
  let G (x y : ℝ) := sunK (x-y) * p y
  let W (x : ℝ) := p x * ∫ y, G x y ∂μ₀
  have hg (x : ℝ) : Function.Periodic (G x) (2*Real.pi) := by
    intro y
    unfold G
    rw [show x-(y+2*Real.pi) = x-y-2*Real.pi by ring, sunK_periodic.sub_eq, hp y]
  have hi (x : ℝ) : Integrable (G x) μ₀ := (sunK_row_memLp x).integrable_mul hLp
  have hW : Function.Periodic W (2*Real.pi) := by
    intro x
    have H : G (x+2*Real.pi) = G x := by
      funext y
      unfold G
      rw [show x+2*Real.pi-y = x-y+2*Real.pi by ring, sunK_periodic (x-y)]
    unfold W
    rw [hp x, H]
  have hWi : Integrable W μ₀ := by
    have hK := sun_polar_KLp (S := Ico (0:ℝ) (2*Real.pi)) Subset.rfl
      (g := fun x => x) measurable_id
    have hH := hK.integrable_mul (sun_polar_tensor hLp hLp)
    refine hH.integral_prod_left.congr (Eventually.of_forall ?_)
    intro x
    change (∫ y, sunK (x-y) * (p x * p y) ∂μ₀) = p x * ∫ y, G x y ∂μ₀
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    unfold G
    ring
  obtain ⟨hA,hB⟩ := sun_polar_halves hm hp hLp θ
  have H (x : ℝ) := sun_reflect_pair_period (hg x) (hi x) θ
  change _ = ∫ x, W x ∂μ₀
  rw [sunPolarEnergy, integral_prod _ (sun_polar_pair_integrable hA hB),
    (sun_reflect_pair_period hW hWi θ).2]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (∫ y, sunPolarPair (fun t => p (t+θ)) (fun t => p (-t+θ)) (x,y) ∂μ₊) =
    W (x+θ) + W (-x+θ)
  unfold W
  rw [(H (x+θ)).2, (H (-x+θ)).2, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (Integrable.const_mul (H (x+θ)).1 (p (x+θ)))
      (Integrable.const_mul (H (-x+θ)).1 (p (-x+θ)))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  unfold sunPolarPair G
  simp only [show x+θ-(y+θ) = x-y by ring, show -x+θ-(y+θ) = -(x+y) by ring,
    show x+θ-(-y+θ) = x+y by ring, show -x+θ-(-y+θ) = -(x-y) by ring, sunK_neg]
  ring

#print axioms sun_polar_pair_integrable
#print axioms sun_sign_of_polar
#print axioms sun_polar_energy_eq

end SteklovOdd
