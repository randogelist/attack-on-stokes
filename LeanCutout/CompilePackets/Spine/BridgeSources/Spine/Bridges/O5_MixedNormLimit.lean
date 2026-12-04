import Spine.Bridges.O5_CrossEnergy
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Data.ENNReal.Holder

/-! # O5: the mixed-norm limit of the physical convection pairing

The spatial exponents are p=2d, q=2d/(d-1), with 1/p+1/q=1/2.
Two L^4-in-time velocity factors therefore multiply into L²_t L²_x.
The remaining gradient factor is in L²_t L²_x. The existing mathlib
continuous bilinear Hölder maps perform both multiplications, and the
pairing is exactly the original iterated integral of the three factors.

Consequently mixed-norm convergence of the two velocities and the
gradient gives convergence of the integrated trilinear term, including
the componentwise sum defining convection. No pointwise-in-time
convergence of unbounded spatial derivatives is required.

This file supplies the limit theorem, not the existence of the native
solenoidal approximants, nor the Sobolev/energy estimates giving these
mixed norms for the original weak paths. No compiler pass is asserted.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators InnerProductSpace

noncomputable section

/-- Lift an identity of positive real reciprocal exponents to ENNReal. -/
theorem holderTriple_ofReal {p q r : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < r) (h : p⁻¹ + q⁻¹ = r⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) := by
  constructor
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_inv_of_pos hr,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hp.le) (inv_nonneg.mpr hq.le), h]

def serrinP (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2*(d:ℝ))
def serrinQ (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2*(d:ℝ)/((d:ℝ)-1))

/-- The spatial Hölder exponents are valid in every finite d >= 2. -/
theorem serrin_holderTriple (d : ℕ) (hd : 2 ≤ d) :
    ENNReal.HolderTriple (serrinP d) (serrinQ d) 2 := by
  have hd' : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hp : 0 < 2*(d:ℝ) := by linarith
  have hq : 0 < 2*(d:ℝ)/((d:ℝ)-1) :=
    div_pos hp (by linarith)
  have he : (2*(d:ℝ))⁻¹ + (2*(d:ℝ)/((d:ℝ)-1))⁻¹ = (2:ℝ)⁻¹ := by
    have hdn : (d:ℝ) ≠ 0 := by linarith
    have hd1 : (d:ℝ)-1 ≠ 0 := by linarith
    field_simp [hdn,hd1]
    <;> ring
  simpa only [serrinP,serrinQ,show ENNReal.ofReal (2:ℝ) = 2 by norm_num] using
    holderTriple_ofReal hp hq (by norm_num : 0 < (2:ℝ)) he

theorem serrin_exponents_ge_one (d : ℕ) (hd : 2 ≤ d) :
    1 ≤ serrinP d ∧ 1 ≤ serrinQ d := by
  have hd' : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  constructor
  · unfold serrinP
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · unfold serrinQ
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ (show 0 < (d:ℝ)-1 by linarith)).2
    linarith

private theorem time_holderTriple : ENNReal.HolderTriple 4 4 2 := by
  have h := holderTriple_ofReal (p:=4) (q:=4) (r:=2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [show ENNReal.ofReal (4:ℝ) = 4 by norm_num,
    show ENNReal.ofReal (2:ℝ) = 2 by norm_num] using h

local instance : ENNReal.HolderTriple 4 4 2 := time_holderTriple
local instance : Fact (1 ≤ (4:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (1:ℝ≥0∞)) := ⟨le_rfl⟩

section Mixed

variable {A I : Type*} [MeasurableSpace A] [MeasurableSpace I]
    (μ : Measure A) (τ : Measure I)

/-- Genuine iterated Bochner Lp spaces. The measure τ may be the
restriction of time volume to an arbitrary finite prefix. -/
abbrev Mixed (p r : ℝ≥0∞) [Fact (1 ≤ p)] := Lp (Lp ℝ p μ) r τ

variable (p q : ℝ≥0∞) [ENNReal.HolderTriple p q 2]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)]

def spaceProduct : Lp ℝ p μ →L[ℝ] Lp ℝ q μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ p q 2

def mixedProduct : Mixed μ τ p 4 →L[ℝ] Mixed μ τ q 4 →L[ℝ] Mixed μ τ 2 2 :=
  (spaceProduct μ p q).holderL τ 4 4 2

/-- Pair the product with the remaining physical derivative. -/
def spacePair : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2

def mixedPair : Mixed μ τ 2 2 →L[ℝ] Mixed μ τ 2 2 →L[ℝ] ℝ :=
  (spacePair μ).lpPairing τ 2 2

def mixedConvection (u : Mixed μ τ p 4) (v : Mixed μ τ q 4)
    (g : Mixed μ τ 2 2) : ℝ :=
  mixedPair μ τ (mixedProduct μ τ p q u v) g

/-- Each spatial product is norm-bounded by the product of the
two spatial Lp norms, with no dimension-dependent constant. -/
theorem mixedProduct_norm_le (u : Mixed μ τ p 4) (v : Mixed μ τ q 4) :
    ‖mixedProduct μ τ p q u v‖ ≤ ‖u‖*‖v‖ := by
  have hs : ‖spaceProduct μ p q‖ ≤ 1 :=
    ((ContinuousLinearMap.mul ℝ ℝ).norm_holderL_le μ p q 2).trans
      (ContinuousLinearMap.opNorm_mul_le ℝ ℝ)
  have ht : ‖mixedProduct μ τ p q u v‖ ≤
      ‖spaceProduct μ p q‖ * ‖u‖ * ‖v‖ := by
    simpa only [mixedProduct,ContinuousLinearMap.holderL_apply_apply] using
      ((spaceProduct μ p q).norm_holder_apply_apply_le (r:=2) u v)
  exact ht.trans (by
    calc
      _ ≤ 1*‖u‖*‖v‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs (norm_nonneg u)) (norm_nonneg v)
      _ = _ := by rw [one_mul])

theorem spacePair_eq_inner (f g : Lp ℝ 2 μ) :
    spacePair μ f g = ⟪f,g⟫_ℝ := by
  rw [spacePair,ContinuousLinearMap.lpPairing_eq_integral,L2.inner_def]
  simp only [ContinuousLinearMap.mul_apply',Real.inner_apply]

theorem mixedPair_eq_inner (f g : Mixed μ τ 2 2) :
    mixedPair μ τ f g = ⟪f,g⟫_ℝ := by
  rw [mixedPair,ContinuousLinearMap.lpPairing_eq_integral,L2.inner_def]
  simp only [spacePair_eq_inner]

/-- Quantitative spacetime Hölder bound for the actual scalar
convection pairing. The finite vector-component sum is handled below. -/
theorem mixedConvection_abs_le (u : Mixed μ τ p 4)
    (v : Mixed μ τ q 4) (g : Mixed μ τ 2 2) :
    |mixedConvection μ τ p q u v g| ≤ ‖u‖*‖v‖*‖g‖ := by
  unfold mixedConvection
  rw [mixedPair_eq_inner]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (mixedProduct_norm_le μ τ p q u v) (norm_nonneg g))

/-- This is the actual spatial-temporal triple integral, not merely
an abstract continuous functional with an unspecified identification. -/
theorem mixedConvection_eq_integral (u : Mixed μ τ p 4) (v : Mixed μ τ q 4)
    (g : Mixed μ τ 2 2) :
    mixedConvection μ τ p q u v =
      ∫ t, ∫ x, (u t x)*(v t x)*(g t x) ∂μ ∂τ := by
  have ht : (fun t => mixedProduct μ τ p q u v t) =ᵐ[τ]
      fun t => spaceProduct μ p q (u t) (v t) := by
    simpa only [mixedProduct,ContinuousLinearMap.holderL_apply_apply] using
      ((spaceProduct μ p q).coeFn_holder u v :
        ((spaceProduct μ p q).holder 2 u v) =ᵐ[τ]
          fun t => spaceProduct μ p q (u t) (v t))
  unfold mixedConvection mixedPair
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [ht] with t ht'
  change spacePair μ (mixedProduct μ τ p q u v t) (g t) = _
  rw [ht']
  unfold spacePair
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  have hx : (fun x => spaceProduct μ p q (u t) (v t) x) =ᵐ[μ]
      fun x => (u t x)*(v t x) := by
    simpa only [spaceProduct,ContinuousLinearMap.holderL_apply_apply,
      ContinuousLinearMap.mul_apply'] using
      ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (u t) (v t) :
        ((ContinuousLinearMap.mul ℝ ℝ).holder 2 (u t) (v t)) =ᵐ[μ]
          fun x => (ContinuousLinearMap.mul ℝ ℝ) (u t x) (v t x))
  filter_upwards [hx] with x hx'
  rw [ContinuousLinearMap.mul_apply',hx']

/-- The entire trilinear functional is jointly continuous for the
4,4,2 time exponents and the p,q,2 space exponents. -/
theorem mixedConvection_continuous :
    Continuous (fun z : (Mixed μ τ p 4 × Mixed μ τ q 4) × Mixed μ τ 2 2 =>
      mixedConvection μ τ p q z.1.1 z.1.2 z.2) := by
  have h : Continuous (fun z : (Mixed μ τ p 4 × Mixed μ τ q 4) × Mixed μ τ 2 2 =>
      mixedProduct μ τ p q z.1.1 z.1.2) :=
    ((mixedProduct μ τ p q).continuous.comp
      (continuous_fst.comp continuous_fst)).clm_apply
        (continuous_snd.comp continuous_fst)
  exact ((mixedPair μ τ).continuous.comp h).clm_apply continuous_snd

/-- Strong mixed-norm convergence supplies the required integrated
nonlinear-rate convergence. No convergence of pointwise derivatives
outside the indicated L² spaces is requested. -/
theorem mixedConvection_tendsto
    {u : Mixed μ τ p 4} {v : Mixed μ τ q 4} {g : Mixed μ τ 2 2}
    (U : ℕ → Mixed μ τ p 4) (V : ℕ → Mixed μ τ q 4) (G : ℕ → Mixed μ τ 2 2)
    (hu : Tendsto U atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v))
    (hg : Tendsto G atTop (𝓝 g)) :
    Tendsto (fun N => ∫ t, ∫ x, (U N t x)*(V N t x)*(G N t x) ∂μ ∂τ)
      atTop (𝓝 (∫ t, ∫ x, (u t x)*(v t x)*(g t x) ∂μ ∂τ)) := by
  have h := (mixedConvection_continuous μ τ p q).continuousAt.tendsto.comp
    ((hu.prodMk_nhds hv).prodMk_nhds hg)
  simpa only [Function.comp_def,mixedConvection_eq_integral] using h

/-- The finite component contraction appearing in the convection term
inherits convergence of each mixed-norm triple. This applies to
sum_{i,j} u_j v_i partial_j w_i, after the physical component adapters. -/
theorem finite_component_convection_tendsto {J : Type*} (s : Finset J)
    (u : J → Mixed μ τ p 4) (v : J → Mixed μ τ q 4) (g : J → Mixed μ τ 2 2)
    (U : ℕ → J → Mixed μ τ p 4) (V : ℕ → J → Mixed μ τ q 4)
    (G : ℕ → J → Mixed μ τ 2 2)
    (hu : ∀ j ∈ s,Tendsto (fun N => U N j) atTop (𝓝 (u j)))
    (hv : ∀ j ∈ s,Tendsto (fun N => V N j) atTop (𝓝 (v j)))
    (hg : ∀ j ∈ s,Tendsto (fun N => G N j) atTop (𝓝 (g j))) :
    Tendsto (fun N => ∑ j ∈ s, ∫ t, ∫ x, (U N j t x)*(V N j t x)*(G N j t x) ∂μ ∂τ)
      atTop (𝓝 (∑ j ∈ s, ∫ t, ∫ x, (u j t x)*(v j t x)*(g j t x) ∂μ ∂τ)) := by
  classical
  apply tendsto_finsetSum s
  intro j hj
  exact mixedConvection_tendsto μ τ p q (fun N => U N j)
    (fun N => V N j) (fun N => G N j) (hu j hj) (hv j hj) (hg j hj)

end Mixed

#check @serrin_holderTriple
#check @mixedConvection_abs_le
#check @mixedConvection_eq_integral
#check @mixedConvection_tendsto
#check @finite_component_convection_tendsto

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
