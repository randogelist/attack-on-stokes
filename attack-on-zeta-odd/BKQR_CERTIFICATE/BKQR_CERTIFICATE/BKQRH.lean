import BKQR_CERTIFICATE.Spine.Strip.Continuation
import BKQR_CERTIFICATE.Spine.Strip.Disk

/-! BKQRH at orders five and seven. The sole conjecture concerns the actual
prime-pair continuation. The other three arguments are separate proof obligations.
This target does not import the finite-grid or dyadic arguments. -/

namespace BKQ.Certificate.Strip

/-- The arithmetic definition of the continuation is fixed in PrimeBKQRH. -/
abbrev CX_BKQRH : Prop := PrimeBKQRH

/-- At the witness, use the conjecture exactly once. -/
theorem rho_bound_of_bkqrh (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hd : DiskBounds) (cx : CX_BKQRH) : rho ≤ 1 / 128 := by
  obtain ⟨B, hb, hline⟩ := cx
  obtain ⟨s, hs, hz, hl⟩ := disk_lower hd parameter parameter_nonneg (parameter_upper ha)
  have hstrip := disk_in_strip hs
  have hb0 : B s = 0 := by
    rw [continuation_formula hp hb hstrip, hz, zero_div]
  have he := hline s hstrip hb0
  unfold parameter at hl
  linarith only [he, hl]

/-- Every row whose first two terms exceed the bound must be irrational. -/
theorem row_of_rho_bound (hr : rho ≤ 1 / 128) (k : ℕ)
    (ht : 1 / 128 < (2 : ℝ)⁻¹ ^ oddOrder k + (3 : ℝ)⁻¹ ^ oddOrder k) :
    Irrational (oddValue k) := by
  by_contra h
  exact (not_lt.mpr ((two_term_lower k).trans ((one_exception h).trans hr))) ht

theorem rows_of_bkqrh (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hd : DiskBounds) (cx : CX_BKQRH) :
    Irrational (oddValue 1) ∧ Irrational (oddValue 2) := by
  have hr := rho_bound_of_bkqrh hp ha hd cx
  exact ⟨row_of_rho_bound hr 1 (by norm_num [oddOrder]),
    row_of_rho_bound hr 2 (by norm_num [oddOrder])⟩

/-- Both Riemann zeta values, with the three unfinished proofs visible. -/
theorem zeta_five_seven_of_bkqrh (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (hd : DiskBounds) (cx : CX_BKQRH) :
    Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re := by
  have h := rows_of_bkqrh hp ha hd cx
  rw [oddValue_eq_zeta, oddValue_eq_zeta] at h
  norm_num [oddOrder] at h
  exact h

end BKQ.Certificate.Strip
