import Spine.Bridges.O3RelativeEnergy
import Spine.Bridges.O3RestartAction

/-!
# O3.4: quantitative absorption at the native midpoint order.

This is the scalar comparison part of physical weak-strong uniqueness.
F is the fourth power of the reference midpoint Sobolev norm, E the
squared L² error, G the squared gradient error, and I the signed
relative convection work. The fourth-power spatial estimate is a
separate physical obligation. The time coefficient is exactly a
constant multiple of the native GGH action density.

Prepared source, not a native work-pass receipt.
-/
namespace AttackOnStokes.Bridges.O3SerrinAbsorption

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

def coefficient (C nu : ℝ) : ℝ := 4 * C^4 / nu^3

theorem coefficient_nonneg (C : ℝ) {nu : ℝ} (hnu : 0 < nu) :
    0 ≤ coefficient C nu := by
  unfold coefficient
  positivity

/-- A fourth-power version of Young absorption. The non-sharp constant
4 suffices; no extra smallness of the reference action is needed. -/
theorem quartic_absorb {C nu F E G I : ℝ}
    (hnu : 0 < nu) (hF : 0 ≤ F) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (h : |I|^4 ≤ C^4 * F * E * G^3) :
    2 * |I| ≤ nu * G + coefficient C nu * F * E := by
  let X : ℝ := nu * G
  let Y : ℝ := coefficient C nu * F * E
  have hx : 0 ≤ X := mul_nonneg hnu.le hG
  have hy : 0 ≤ Y := mul_nonneg
    (mul_nonneg (coefficient_nonneg C hnu) hF) hE
  have hxy : 4*X*Y ≤ (X+Y)^2 := by
    nlinarith only [sq_nonneg (X-Y)]
  have hx2 : X^2 ≤ (X+Y)^2 :=
    pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) 2
  have hpow : (2*|I|)^4 ≤ (X+Y)^4 := calc
    _ = 16*|I|^4 := by ring
    _ ≤ 16*(C^4*F*E*G^3) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 4*X^3*Y := by
      dsimp [X,Y,coefficient]
      field_simp [hnu.ne'] <;> ring
    _ = X^2*(4*X*Y) := by ring
    _ ≤ (X+Y)^2*(X+Y)^2 :=
      mul_le_mul hx2 hxy (by positivity) (by positivity)
    _ = _ := by ring
  change 2*|I| ≤ X+Y
  by_contra! hlt
  exact (not_lt_of_ge hpow)
    (pow_lt_pow_left₀ hlt (add_nonneg hx hy) (by decide : (4:ℕ) ≠ 0))

/-- The product with the bounded squared energy error is genuinely
integrable; this avoids using a totalized integral of the error. -/
theorem integrable_error_work {T C nu B : ℝ}
    (hnu : 0 < nu) (hB : 0 ≤ B)
    (F E : ℝ → ℝ)
    (hF : IntegrableOn F (Icc 0 T))
    (hE : AEStronglyMeasurable E (volume.restrict (Icc 0 T)))
    (nonneg : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ F r ∧ 0 ≤ E r)
    (bound : ∀ᵐ r ∂volume.restrict (Icc 0 T), E r ≤ B) :
    IntegrableOn (fun r => coefficient C nu * F r * E r) (Icc 0 T) := by
  have hc := coefficient_nonneg C hnu
  apply (hF.const_mul (coefficient C nu * B)).mono'
    ((hF.aestronglyMeasurable.const_mul (coefficient C nu)).mul hE)
  filter_upwards [nonneg,bound] with r hr hb
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hc hr.1) hr.2)]
  calc
    _ ≤ (coefficient C nu * F r)*B :=
      mul_le_mul_of_nonneg_left hb (mul_nonneg hc hr.1)
    _ = _ := by ring

/-- Relative convection work is integrable as soon as its actual
measurability and spatial quartic estimate are available. -/
theorem integrable_convection {T C nu : ℝ} (hnu : 0 < nu)
    (F E G I : ℝ → ℝ)
    (hG : IntegrableOn G (Icc 0 T))
    (hFE : IntegrableOn (fun r => coefficient C nu * F r * E r) (Icc 0 T))
    (hI : AEStronglyMeasurable I (volume.restrict (Icc 0 T)))
    (spatial : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      0 ≤ F r ∧ 0 ≤ E r ∧ 0 ≤ G r ∧
        |I r|^4 ≤ C^4 * F r * E r * (G r)^3) :
    IntegrableOn I (Icc 0 T) := by
  apply ((hG.const_mul nu).add hFE |>.const_mul (1/2 : ℝ)).mono' hI
  filter_upwards [spatial] with r hr
  have h := quartic_absorb hnu hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  rw [Real.norm_eq_abs]
  change |I r| ≤ (1/2 : ℝ)*(nu*G r+coefficient C nu*F r*E r)
  linarith only [h]

/-- Absorb one viscosity share of the actual relative dissipation.
The remaining estimate is the Volterra inequality of O3RelativeEnergy. -/
theorem absorb_interval {T C nu : ℝ} (hnu : 0 < nu)
    (F E G I : ℝ → ℝ)
    (hG : IntegrableOn G (Icc 0 T))
    (hFE : IntegrableOn (fun r => coefficient C nu * F r * E r) (Icc 0 T))
    (hI : AEStronglyMeasurable I (volume.restrict (Icc 0 T)))
    (spatial : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      0 ≤ F r ∧ 0 ≤ E r ∧ 0 ≤ G r ∧
        |I r|^4 ≤ C^4 * F r * E r * (G r)^3)
    (energy : E T + 2*nu*(∫ r in Icc 0 T,G r) ≤
      2*(∫ r in Icc 0 T,I r)) :
    E T ≤ ∫ r in Icc 0 T, coefficient C nu * F r * E r := by
  have hi := integrable_convection hnu F E G I hG hFE hI spatial
  have habs : (∫ r in Icc 0 T, 2*I r) ≤
      ∫ r in Icc 0 T, nu*G r+coefficient C nu*F r*E r := by
    apply integral_mono_ae (hi.const_mul 2) ((hG.const_mul nu).add hFE)
    filter_upwards [spatial] with r hr
    exact (mul_le_mul_of_nonneg_left (le_abs_self (I r)) (by norm_num)).trans
      (quartic_absorb hnu hr.1 hr.2.1 hr.2.2.1 hr.2.2.2)
  rw [integral_const_mul,integral_add (hG.const_mul nu) hFE,
    integral_const_mul] at habs
  have hnonneg : 0 ≤ ∫ r in Icc 0 T,G r := by
    apply integral_nonneg_of_ae
    filter_upwards [spatial] with r hr using hr.2.2.1
  linarith only [energy,habs,mul_nonneg hnu.le hnonneg]

/-- On each closed slab, exact relative energy and the spatial estimate
give equality without differentiability of the weak error in time. -/
theorem zero_of_serrin {C nu : ℝ} (hnu : 0 < nu) (F E G I : ℝ → ℝ)
    (hF : ∀ t, 0 ≤ t → 0 ≤ F t)
    (hE : ∀ t, 0 ≤ t → 0 ≤ E t)
    (Fint : ∀ T, 0 ≤ T → IntegrableOn F (Icc 0 T))
    (Gint : ∀ T, 0 ≤ T → IntegrableOn G (Icc 0 T))
    (FEint : ∀ T, 0 ≤ T → IntegrableOn
      (fun r => coefficient C nu*F r*E r) (Icc 0 T))
    (Imeas : ∀ T, 0 ≤ T → AEStronglyMeasurable I (volume.restrict (Icc 0 T)))
    (spatial : ∀ T, 0 ≤ T → ∀ᵐ r ∂volume.restrict (Icc 0 T),
      0 ≤ F r ∧ 0 ≤ E r ∧ 0 ≤ G r ∧
        |I r|^4 ≤ C^4*F r*E r*(G r)^3)
    (energy : ∀ T, 0 ≤ T → E T + 2*nu*(∫ r in Icc 0 T,G r) ≤
      2*(∫ r in Icc 0 T,I r)) :
    ∀ t, 0 ≤ t → E t = 0 := by
  intro t ht
  let k := fun r => coefficient C nu*F r
  have hk : ∀ r ∈ Icc 0 t, 0 ≤ k r :=
    fun r hr => mul_nonneg (coefficient_nonneg C hnu) (hF r hr.1)
  have hi : IntegrableOn k (Icc 0 t) := (Fint t ht).const_mul _
  have bound (T : ℝ) (hT : 0 ≤ T) :
      E T ≤ ∫ r in Icc 0 T,k r*E r :=
    absorb_interval hnu F E G I (Gint T hT) (FEint T hT)
      (Imeas T hT) (spatial T hT) (energy T hT)
  exact O3RelativeEnergy.zero_of_volterra ht E k (fun r hr => hE r hr.1)
    hk hi (FEint t ht) (fun r hr => bound r hr.1) t ⟨ht,le_rfl⟩

#check @quartic_absorb
#check @absorb_interval
#check @zero_of_serrin
end
end AttackOnStokes.Bridges.O3SerrinAbsorption
