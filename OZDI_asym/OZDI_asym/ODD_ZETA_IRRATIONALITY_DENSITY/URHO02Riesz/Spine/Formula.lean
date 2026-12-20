import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Mass
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Kernel
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Line
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Arch
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Mean

/-!
The differenced formula has a one-sided consequence at square-root scale.
We isolate the formula as an explicit hypothesis, including all signs,
multiplicities and the two uncentered endpoints. It contains no error term.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open Filter Infrastructure TheEndOfRH SplitPNT GrandReadout

variable {K : Type} [Field K] [NumberField K] (F : FieldCompletion K)

def zeroMass (i : F.object.completion.Root) : ℝ :=
  (F.object.completion.mass i : ℝ) / (1 + i.val.im^2)

def zeroTerm (x : ℝ) (i : F.object.completion.Root) : ℝ :=
  (F.object.completion.mass i : ℝ) * (pairedKernel x (1/2 + i.val)).re

theorem zeroTerm_bound (hb : BoundaryFree F) (rh : DedekindFieldRH K)
    {x : ℝ} (hx : 1 ≤ x) (i : F.object.completion.Root) :
    ‖zeroTerm F x i‖ ≤ zeroMass F i * (24 * x ^ ((1 : ℝ)/2)) := by
  have hk := pairedKernel_bound hx (field_root_line F hb rh i)
  have he : (1/2 + i.val : ℂ).im = i.val.im := by simp
  rw [he] at hk
  unfold zeroTerm zeroMass
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤
    (F.object.completion.mass i : ℝ))]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hk)
    (Nat.cast_nonneg (F.object.completion.mass i))).trans ?_
  exact le_of_eq (by ring)

theorem zero_series (ho : F.object.OrderBound) (hb : BoundaryFree F)
    (rh : DedekindFieldRH K) {x : ℝ} (hx : 1 ≤ x) :
    Summable (zeroTerm F x) ∧
    (∑' i, zeroTerm F x i) ≤ (∑' i, zeroMass F i) * (24 * x ^ ((1 : ℝ)/2)) := by
  have hm : Summable (zeroMass F) := field_reciprocal_mass F ho
  have hu := hm.mul_right (24 * x ^ ((1 : ℝ)/2))
  have hs : Summable (zeroTerm F x) :=
    Summable.of_norm_bounded hu (zeroTerm_bound F hb rh hx)
  refine ⟨hs, ?_⟩
  rw [← tsum_mul_right]
  exact hs.tsum_le_tsum (fun i => (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using zeroTerm_bound F hb rh hx i)) hu

/-- W₁(x) = x/2 - 1 + 1/(2x). The term with shift 1 is W₋₁.
The remaining shifts are exactly those of the completed field object.
We need the formula only at positive fourth powers. -/
def PairedFormula : Prop :=
  ∀ᶠ m : ℕ in atTop,
    let x := ((m^4 : ℕ) : ℝ)
    riesz (pairedLambda K) (m^4) =
      x / 2 - 1 + 1 / (2*x) - archTerm x 1 -
      (∑ k, archTerm x (F.gamma.shift k)) - ∑' i, zeroTerm F x i

theorem arch_sum {x : ℝ} (hx : 1 ≤ x) :
    (∑ k, archTerm x (F.gamma.shift k)) ≤
      (F.gamma.degree : ℝ) * (2 * x ^ ((1 : ℝ)/2)) := by
  calc
    _ ≤ ∑ _k : Fin F.gamma.degree, 2 * x ^ ((1 : ℝ)/2) :=
      Finset.sum_le_sum fun k _ => archTerm_le hx (F.shifts k)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]

/-- GRH is used through the completed-root line in zero_series.
The conclusion is at 1/2 for the full coefficients. Only the subsequent
pass to completely split primes will require a positive exponent gap. -/
theorem square_root_field (ho : F.object.OrderBound) (hb : BoundaryFree F)
    (formula : PairedFormula F) (rh : DedekindFieldRH K) : FieldFourth K (1/2) := by
  let M := ∑' i, zeroMass F i
  have hm : 0 ≤ M := tsum_nonneg fun i => by unfold zeroMass; positivity
  refine ⟨3 + 2 * (F.gamma.degree : ℝ) + 24 * M, by positivity, ?_⟩
  filter_upwards [formula, eventually_gt_atTop (0 : ℕ)] with m h hm0
  let x := ((m^4 : ℕ) : ℝ)
  have hx : 1 ≤ x := by
    unfold x
    exact_mod_cast (show 1 ≤ m^4 from (show 0 < m^4 by positivity))
  have hz : (∑' i, zeroTerm F x i) ≤ M * (24 * x ^ ((1 : ℝ)/2)) :=
    (zero_series F ho hb rh hx).2
  have h1 := archTerm_le hx (show 0 ≤ (1 : ℂ).re by simp)
  have ha := arch_sum F hx
  have hp := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/2)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hv : 0 ≤ 1 / (2*x) := by positivity
  refine le_trans ?_ (paired_le_field K (m^4))
  change x / 2 - (3 + 2 * (F.gamma.degree : ℝ) + 24 * M) * x ^ ((1 : ℝ)/2) ≤ _
  change riesz (pairedLambda K) (m^4) = x / 2 - 1 + 1 / (2*x) - archTerm x 1 -
    (∑ k, archTerm x (F.gamma.shift k)) - ∑' i, zeroTerm F x i at h
  linarith only [h, hz, h1, ha, hp, hv]

theorem fieldFourth_mono {a b : ℝ} (hab : a ≤ b) (h : FieldFourth K a) :
    FieldFourth K b := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, eventually_gt_atTop (0 : ℕ)] with m hm hm0
  have hx : (1 : ℝ) ≤ ((m^4 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ m^4 from (show 0 < m^4 by positivity))
  exact le_trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hab) hC) _) hm

end Secondgen.Admission.OddURH.O02Riesz

end
