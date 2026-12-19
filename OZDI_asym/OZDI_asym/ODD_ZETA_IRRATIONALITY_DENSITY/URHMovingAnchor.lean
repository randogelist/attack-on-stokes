import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHField

/-!
# A moving-anchor criterion for the remaining sectors

Use centered coordinates and the off-axis kernel from
LanglandsAssembly/PLSIAHVRPNTExhaustion. A reflected off-axis pair
has a right-hand atom with positive abscissa x and mass at least one.
For B > x + y²/x its contribution already exceeds 1/B.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory

def axisKernel (B : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≠ 0 ∧ p.1 < B then (B - p.1) / ((B - p.1)^2 + p.2^2) else 0

theorem axisKernel_nonneg (B : ℝ) (p : ℝ × ℝ) : 0 ≤ axisKernel B p := by
  unfold axisKernel
  split_ifs with h
  · exact div_nonneg (sub_nonneg.mpr h.2.le) (by positivity)
  · exact le_rfl

theorem axisKernel_threshold {x y B : ℝ} (hx : 0 < x)
    (hb : x + y^2 / x < B) : 1 < B * axisKernel B (x,y) := by
  have h : y^2 / x < B - x := by linarith
  have hu : 0 < B - x := lt_of_le_of_lt (by positivity) h
  have hy : y^2 < (B-x) * x := (div_lt_iff₀ hx).mp h
  rw [axisKernel, if_pos (show x ≠ 0 ∧ x < B from ⟨hx.ne', sub_pos.mp hu⟩)]
  change 1 < B * ((B - x) / ((B - x)^2 + y^2))
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity : 0 < (B - x)^2 + y^2)]
  nlinarith only [hy]

theorem atom_lower_bound {μ : Measure (ℝ × ℝ)} {x y B : ℝ} (hx : 0 < x)
    (hm : 1 ≤ μ.real {(x,y)}) (hb : x + y^2 / x < B)
    (hi : Integrable (axisKernel B) μ) :
    1 < B * ∫ p, axisKernel B p ∂μ := by
  have hB : 0 < B := lt_trans (by positivity) hb
  have hl := setIntegral_le_integral (s := {(x,y)}) hi
    (ae_of_all _ (axisKernel_nonneg B))
  rw [integral_singleton, smul_eq_mul] at hl
  have hk : axisKernel B (x,y) ≤ ∫ p, axisKernel B p ∂μ :=
    (le_mul_of_one_le_left (axisKernel_nonneg B (x,y)) hm).trans hl
  exact (axisKernel_threshold hx hb).trans_le (mul_le_mul_of_nonneg_left hk hB.le)

/-- The same centered divisor is used for all anchors. The arithmetic
readout is already identified with the critical contribution. Only the
difference identity and the two indicated zero readouts are used. -/
structure AxisReadout (Z : ℂ → Prop) (B full arithmetic : ℕ → ℝ) where
  divisor : Measure (ℝ × ℝ)
  grows : Tendsto B atTop atTop
  atom : ∀ s, Z s → s.re ≠ 1/2 →
    ∃ y : ℝ, 1 ≤ divisor.real {(|s.re - 1/2|,y)}
  support : ∀ᵐ p ∂divisor, ∃ s, Z s ∧ p.1 = s.re - 1/2
  integrable : ∀ j, Integrable (axisKernel (B j)) divisor
  gap : ∀ j, full j - arithmetic j = ∫ p, axisKernel (B j) p ∂divisor

variable {Z : ℂ → Prop} {B full arithmetic : ℕ → ℝ}

theorem AxisReadout.eventual_excess (W : AxisReadout Z B full arithmetic)
    {s : ℂ} (hs : Z s) (hne : s.re ≠ 1/2) :
    ∀ᶠ j in atTop, 1 < B j * (full j - arithmetic j) := by
  obtain ⟨y,hm⟩ := W.atom s hs hne
  have hx := abs_pos.mpr (sub_ne_zero.mpr hne)
  filter_upwards [W.grows.eventually (eventually_gt_atTop
    (|s.re - 1/2| + y^2 / |s.re - 1/2|))] with j hj
  rw [W.gap]
  exact atom_lower_bound hx hm hj (W.integrable j)

theorem AxisReadout.iff_sparse (W : AxisReadout Z B full arithmetic) :
    (∀ s, Z s → s.re = (1:ℝ)/2) ↔
      ∃ᶠ j in atTop, B j * (full j - arithmetic j) ≤ 1 := by
  constructor
  · intro h
    refine (Eventually.of_forall ?_).frequently
    intro j
    have hz : axisKernel (B j) =ᵐ[W.divisor] (fun _ => 0) := by
      filter_upwards [W.support] with p hp
      obtain ⟨s,hs,he⟩ := hp
      simp [axisKernel,he,h s hs]
    rw [W.gap, integral_congr_ae hz, integral_zero, mul_zero]
    exact zero_le_one
  · intro h s hs
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := (h.and_eventually (W.eventual_excess hs hn)).exists
    exact (not_lt.mpr hj) hj'

/-- The arithmetic approximations may use different cutoffs at every
anchor. Only the total of the two one-sided errors matters. -/
theorem AxisReadout.of_estimates (W : AxisReadout Z B full arithmetic)
    (R : ℕ → ℝ) (c : ℝ)
    (h : ∃ᶠ j in atTop, B j * (full j - R j) ≤ c ∧
      B j * (R j - arithmetic j) ≤ 1 - c) :
    ∀ s, Z s → s.re = (1:ℝ)/2 := by
  apply W.iff_sparse.mpr
  refine h.mono ?_
  intro j hj
  linarith only [hj.1,hj.2]

theorem universal_iff_sparse_exhaustion {ι κ : Type} (marked : ι → ℂ → Prop)
    (extra : κ → ℂ → Prop)
    (split : ∀ s, (∃ i, marked i s) ↔ CharacterZero s ∨ ∃ k, extra k s)
    {b f a : κ → ℕ → ℝ} (W : ∀ k, AxisReadout (extra k) (b k) (f k) (a k)) :
    (∀ i s, marked i s → s.re = (1:ℝ)/2) ↔
      ∀ k, ∃ᶠ j in atTop, b k j * (f k j - a k j) ≤ 1 := by
  rw [universal_iff_remaining marked (fun s => ∃ k, extra k s) split]
  constructor
  · intro h k
    exact (W k).iff_sparse.mp fun s hs => h s ⟨k,hs⟩
  · rintro h s ⟨k,hs⟩
    exact (W k).iff_sparse.mpr (h k) s hs

#print axioms New.grh
#print axioms literal_primitive
#print axioms DirichletPart.regular
#print axioms inverse_eq_of_frequent
#print axioms right_of_sparse_dirichlet
#print axioms right_of_residual_mass
#print axioms right_of_residual_panels
#print axioms universal_iff_remaining
#print axioms universal_of_dirichlet_and_residual
#print axioms universal_of_sparse_products
#print axioms pairedFactor_entire
#print axioms pairedFactor_regular
#print axioms pairedFactor_nontrivial
#print axioms pairedFactor_reflected
#print axioms pairedFactor_obstruction
#print axioms extra_sector_obstruction
#print axioms direct_series_of_sparse
#print axioms Continues.unique
#print axioms DirichletPart.strip
#print axioms field_line_of_sparse
#print axioms field_line_of_sparse_product
#print axioms ideals_degree_one
#print axioms dedekind_degree_one
#print axioms field_line_degree_one
#print axioms field_line_rat
#print axioms axisKernel_threshold
#print axioms atom_lower_bound
#print axioms AxisReadout.eventual_excess
#print axioms AxisReadout.iff_sparse
#print axioms AxisReadout.of_estimates
#print axioms universal_iff_sparse_exhaustion

end Secondgen.Admission.OddURH

end
