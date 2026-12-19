import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHDiagonal
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPower
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AnchorFrontier

/-!
# A rational criterion built from the even binomial iteration

At difference order k use iteration 2k at every node. Its uniform geometric
error absorbs the entire binomial mass. The resulting sequence of rational
numbers has exactly the same weighted summability tests as the differences
of the reciprocal zeta samples.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter Anchored OZDIAsym.OddDensity

def Moment (c : ℕ → ℂ) (t : ℝ) : Prop :=
  Summable (fun k : ℕ => ((k:ℝ)+1)^t * ‖c k‖)

private theorem add_error {c d : ℕ → ℂ} {t : ℝ} (ht : t ≤ 1) (hd : Moment d t)
    (h : ∀ k, ‖c k - d k‖ ≤ (2 * (139/216:ℝ)^2)^k * centered 0) :
    Moment c t := by
  let r : ℝ := 2 * (139/216:ℝ)^2
  have hr : ‖r‖ < 1 := by unfold r; norm_num [Real.norm_eq_abs]
  have hs : Summable (fun k : ℕ => ((k:ℝ)+1) * (r^k * centered 0)) := by
    simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, mul_assoc] using
      (summable_choose_mul_geometric_of_norm_lt_one 1 hr).mul_right (centered 0)
  unfold Moment at *
  apply (hs.add hd).of_nonneg_of_le (fun _ => by positivity)
  intro k
  have hp : (0:ℝ) ≤ ((k:ℝ)+1)^t := by positivity
  have hn : ‖c k‖ ≤ ‖c k - d k‖ + ‖d k‖ := by
    simpa only [sub_add_cancel] using norm_add_le (c k - d k) (d k)
  apply (mul_le_mul_of_nonneg_left hn hp).trans
  rw [mul_add]
  exact add_le_add (mul_le_mul (Real.rpow_le_self_of_one_le (by simp) ht)
    (h k) (norm_nonneg _) (by positivity)) le_rfl

theorem diag_iff {t : ℝ} (ht : t ≤ 1) :
    Moment diag t ↔ Moment (delta (samples riemannZeta)) t :=
  ⟨fun h => add_error ht h diag_error,
   fun h => add_error ht h fun k => by rw [norm_sub_rev]; exact diag_error k⟩

theorem diag_negative {t : ℝ} (h0 : -1 < t) (h1 : t < 0) :
    Moment diag t :=
  (diag_iff (h1.le.trans zero_le_one)).mpr (control_negative zeta_control_one h0 h1)

theorem diag_quarter :
    (∀ t : ℝ, 0 < t → t < 1/4 → Moment diag t) ↔ Quarter (samples riemannZeta) := by
  rw [quarter_iff_weighted]
  constructor
  · intro h t ht ht'
    exact (diag_iff (by linarith : t ≤ 1)).mp (h t ht ht')
  · intro h t ht ht'
    exact (diag_iff (by linarith : t ≤ 1)).mpr (h t ht ht')

theorem rh_of_rational_diagonal
    (h : ∀ t : ℝ, 0 < t → t < 1/4 → Moment diag t) : RiemannHypothesis :=
  zeta_of_quarter (diag_quarter.mp h)

/-- The prior tail rigidity theorem lets us take samples from any solution
of the rational binomial equations. -/
theorem rh_of_binomial_solution {y : ℕ → ℝ} (ho : UnitRows y)
    (he : ∀ᶠ j in atTop, y j = forcing j + P y j)
    (hw : Weighted (fun j => (((1 + y j : ℝ) : ℂ))⁻¹)) : RiemannHypothesis := by
  have heq : (fun j => (((1 + y j : ℝ) : ℂ))⁻¹) = samples riemannZeta := by
    funext j
    rw [unit_eventual_unique ho he]
    simp only [samples, Complex.ofReal_add, Complex.ofReal_one, centered_eq, add_sub_cancel]
    push_cast
    rw [add_comm (3:ℂ)]
  rw [heq] at hw
  exact zeta_of_quarter hw.quarter

#print axioms diag_rational
#print axioms diag_error
#print axioms diag_negative
#print axioms diag_quarter
#print axioms rh_of_rational_diagonal
#print axioms rh_of_binomial_solution
#print axioms primitive_grh_of_quarter
#print axioms universal_of_quarter

end Secondgen.Admission.OddURH

end
