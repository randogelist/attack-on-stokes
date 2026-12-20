import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06AbelLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# WX-06. The exact Abel series on the open half-plane

Use the L-series of the cumulative error itself as the majorant. The
shift by one comes from the difference between adjacent powers.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

variable {E : ℕ → ℂ}

theorem norm_abelTerm_le (h0 : E 0 = 0) (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖abelTerm E n s‖ ≤ ‖s‖ * ‖LSeries.term E (s+1) n‖ := by
  by_cases hn : n = 0
  · simp [hn, abelTerm, h0]
  have hp := Nat.pos_of_ne_zero hn
  rw [abelTerm, norm_mul, LSeries.norm_term_eq, if_neg hn]
  refine (mul_le_mul_of_nonneg_left (norm_decay_step n hp s hs) (norm_nonneg _)).trans_eq ?_
  rw [Complex.add_re, Complex.one_re, show -s.re - 1 = -(s.re+1) by ring,
    Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  ring

private theorem abel_majorant (he : SquareRootError E) (h0 : E 0 = 0)
    {a : ℝ} (ha : 1/2 < a) (R : ℝ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n : ℕ, ∀ s : ℂ, a ≤ s.re → ‖s‖ ≤ R →
      ‖abelTerm E n s‖ ≤ u n := by
  let z : ℂ := (a : ℂ) + 1
  have hz : (3/2 : ℝ) < z.re := by
    simp only [z, Complex.add_re, Complex.one_re, Complex.ofReal_re]
    linarith
  have ht : Summable (LSeries.term E z) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := E) (s := z)
      (he.abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
  refine ⟨fun n => R * ‖LSeries.term E z n‖, ht.norm.mul_left R, ?_⟩
  intro n s hs hr
  have hs0 : 0 < s.re := by linarith
  have hz' : z.re ≤ (s+1).re := by
    simp only [z, Complex.add_re, Complex.ofReal_re]
    exact add_le_add hs le_rfl
  exact (norm_abelTerm_le h0 n hs0).trans
    (mul_le_mul hr (LSeries.norm_term_le_of_re_le_re E hz' n)
      (norm_nonneg _) ((norm_nonneg s).trans hr))

theorem SquareRootError.abel_summable (he : SquareRootError E) (h0 : E 0 = 0)
    {s : ℂ} (hs : 1/2 < s.re) : Summable (fun n => abelTerm E n s) := by
  obtain ⟨_, hu, hb⟩ := abel_majorant he h0 hs ‖s‖
  exact Summable.of_norm (hu.of_nonneg_of_le (fun n => norm_nonneg _)
    (fun n => hb n s le_rfl le_rfl))

theorem abelTerm_diff (h0 : E 0 = 0) (n : ℕ) :
    Differentiable ℂ (abelTerm E n) := by
  by_cases hn : n = 0
  · have eq : abelTerm E n = fun _ => 0 := by
      funext s
      simp [hn, abelTerm, h0]
    rw [eq]
    exact differentiable_const _
  exact (differentiable_const (E n)).mul
    ((decay_diff n (Nat.pos_of_ne_zero hn)).sub (decay_diff (n+1) (Nat.succ_pos n)))

theorem SquareRootError.abel_analytic (he : SquareRootError E) (h0 : E 0 = 0) :
    AnalyticOnNhd ℂ (abelTransform E) {s : ℂ | 1/2 < s.re} := by
  intro z hz
  obtain ⟨a, ha, haz⟩ := exists_between (show (1:ℝ)/2 < z.re from hz)
  let R := ‖z‖ + 1
  let U := {s : ℂ | a < s.re} ∩ {s : ℂ | ‖s‖ < R}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hzU : z ∈ U := ⟨haz, lt_add_one ‖z‖⟩
  obtain ⟨u, hu, hb⟩ := abel_majorant he h0 ha R
  have hd : DifferentiableOn ℂ (abelTransform E) U :=
    Complex.differentiableOn_tsum_of_summable_norm (F := abelTerm E) hu
      (fun i => (abelTerm_diff h0 i).differentiableOn) ho
      (fun i w hw => hb i w hw.1.le hw.2.le)
  exact hd.analyticOnNhd ho z hzU

end Secondgen.Admission.OddURH.WX06

end
