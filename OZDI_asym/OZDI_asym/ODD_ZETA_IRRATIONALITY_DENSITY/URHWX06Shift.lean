import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06SecondStep

/-!
# WX-06. Two domains for the discrete prefix transform

The exact Abel kernel gains one power. Removing its first Taylor term
gains a second power, so the remainder is analytic at the potential boundary.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open scoped ComplexOrder

variable {u : ℕ → ℂ} {b : ℝ} {t : ℂ}

private theorem shifted_series {D : ℕ → ℂ → ℂ} {d : ℝ}
    (hu : LSeries.abscissaOfAbsConv u ≤ (b : EReal))
    (hd : ∀ n, Differentiable ℂ (D n))
    (hbound : ∀ (n : ℕ) (s : ℂ) (R : ℝ), 0 < s.re → ‖s‖ ≤ R →
      ‖D n s‖ ≤ R * (R+1) * ‖LSeries.term u (s + d) n‖)
    (ht : 0 < t.re) (hb : b < t.re + d) :
    Summable (fun n => D n t) ∧ AnalyticAt ℂ (fun z => ∑' n, D n z) t := by
  obtain ⟨a, ha, hat⟩ := exists_between (max_lt_iff.mpr ⟨ht, sub_lt_iff_lt_add.mpr hb⟩)
  obtain ⟨ha0, ha'⟩ := max_lt_iff.mp ha
  let z : ℂ := ↑(a+d)
  let R := ‖t‖ + 1
  let U := {s : ℂ | a < s.re} ∩ {s : ℂ | ‖s‖ < R}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have htU : t ∈ U := ⟨hat, lt_add_one ‖t‖⟩
  have hz : b < z.re := by
    simp only [z, Complex.ofReal_re]
    linarith
  have hs : Summable (LSeries.term u z) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (hu.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
  have hm := hs.norm.mul_left (R * (R+1))
  have hmaj (i : ℕ) (w : ℂ) (hw : w ∈ U) :
      ‖D i w‖ ≤ R * (R+1) * ‖LSeries.term u z i‖ := by
    have hle : z.re ≤ (w + d).re := by
      simp only [z, Complex.add_re, Complex.ofReal_re]
      exact add_le_add hw.1.le le_rfl
    refine (hbound i w R (ha0.trans hw.1) hw.2.le).trans ?_
    exact mul_le_mul_of_nonneg_left (LSeries.norm_term_le_of_re_le_re u hle i)
      (by dsimp [R]; positivity)
  have hdiff : DifferentiableOn ℂ (fun w => ∑' n, D n w) U :=
    Complex.differentiableOn_tsum_of_summable_norm (F := D) hm
      (fun i => (hd i).differentiableOn) ho hmaj
  exact ⟨Summable.of_norm (hm.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => hmaj i t htU)), hdiff.analyticOnNhd ho t htU⟩

theorem abel_at (h0 : u 0 = 0) (hu : LSeries.abscissaOfAbsConv u ≤ (b : EReal))
    (ht : 0 < t.re) (hb : b < t.re + 1) :
    Summable (fun n => abelTerm u n t) ∧ AnalyticAt ℂ (abelTransform u) t := by
  refine shifted_series (D := abelTerm u) (d := 1) hu (abelTerm_diff h0) ?_ ht hb
  intro n s R hs hr
  rw [Complex.ofReal_one]
  refine (norm_abelTerm_le h0 n hs).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  nlinarith [sq_nonneg R]

def shiftTerm (u : ℕ → ℂ) (n : ℕ) (s : ℂ) := u n * stepRemainder n s

def shiftTail (u : ℕ → ℂ) (s : ℂ) := ∑' n, shiftTerm u n s

theorem shift_at (h0 : u 0 = 0) (hu : LSeries.abscissaOfAbsConv u ≤ (b : EReal))
    (ht : 0 < t.re) (hb : b < t.re + 2) :
    Summable (fun n => shiftTerm u n t) ∧ AnalyticAt ℂ (shiftTail u) t := by
  refine shifted_series (D := shiftTerm u) (d := 2) hu ?_ ?_ ht hb
  · intro n
    by_cases hn : n = 0
    · have h : shiftTerm u n = fun _ => 0 := by
        funext z
        simp [shiftTerm, hn, h0]
      rw [h]
      exact differentiable_const _
    exact (differentiable_const (u n)).mul (stepRemainder_diff n (Nat.pos_of_ne_zero hn))
  intro n s R hs hr
  by_cases hn : n = 0
  · simp [hn, shiftTerm, h0]
  have hR : 0 ≤ R := (norm_nonneg _).trans hr
  have hr' : ‖s+1‖ ≤ R+1 := by
    simpa only [norm_one] using (norm_add_le s 1).trans (add_le_add hr le_rfl)
  rw [shiftTerm, norm_mul, LSeries.norm_term_eq, if_neg hn]
  refine (mul_le_mul_of_nonneg_left (norm_stepRemainder n (Nat.pos_of_ne_zero hn) s hs)
    (norm_nonneg _)).trans ?_
  rw [Complex.add_re, Complex.ofReal_re, show -s.re - 2 = -(s.re+2) by ring,
    Real.rpow_neg (Nat.cast_nonneg n)]
  rw [← mul_assoc ‖u n‖, mul_comm ‖u n‖, mul_assoc (‖s‖ * ‖s+1‖), ← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_mul hr hr' (norm_nonneg _) hR) (by positivity)

theorem abel_shift (h0 : u 0 = 0) (hu : LSeries.abscissaOfAbsConv u ≤ (b : EReal))
    (ht : 0 < t.re) (hb : b < t.re + 1) :
    abelTransform u t = t * LSeries u (t+1) + shiftTail u t := by
  have hb' : b < (t+1).re := by simpa only [Complex.add_re, Complex.one_re] using hb
  have h : Summable (LSeries.term u (t+1)) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (hu.trans_lt (EReal.coe_lt_coe_iff.mpr hb'))
  have hs := (shift_at h0 hu ht (by linarith)).1
  unfold abelTransform shiftTail LSeries
  rw [← tsum_mul_left, ← (h.mul_left t).tsum_add hs]
  apply tsum_congr
  intro n
  rw [LSeries.term_def₀ h0, abelTerm, shiftTerm, stepRemainder]
  unfold decay
  ring

theorem abel_nonneg (h0 : u 0 = 0) (hu : 0 ≤ u) {x : ℝ} (hx : 0 < x) :
    0 ≤ (abelTransform u x).re := by
  have h : 0 ≤ abelTransform u x := by
    refine tsum_nonneg fun n => ?_
    by_cases hn : n = 0
    · simp [abelTerm, hn, h0]
    exact mul_nonneg (hu n) (stepReal_pos n (Nat.pos_of_ne_zero hn) hx)
  exact (Complex.nonneg_iff.mp h).1

#print axioms shifted_series

end Secondgen.Admission.OddURH.WX06

end
