import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Boundary
import KTheta6N.Spine.PNTA_Wiener

/-! BX04a–b. Relate the positive integers in Boundary.Expansion to LSeries.
The zero term is inserted exactly once. No estimate for partial sums is used. -/

set_option autoImplicit false
noncomputable section

namespace GL2WienerIkehara
open GL2Improvement.Boundary

def shifted (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => c n

/-- Write out the cast used by PNTA_Wiener's file-local function coercion. -/
def coeff (c : ℕ → ℝ) (n : ℕ) : ℂ := (shifted c n : ℂ)

theorem shifted_nonneg {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) : 0 ≤ shifted c := by
  intro n
  cases n with
  | zero => exact le_rfl
  | succ n => exact hc n

theorem term_succ (c : ℕ → ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (coeff c) s (n + 1) =
      (c n : ℂ) * Complex.exp (-s * (Real.log ((n : ℝ) + 1) : ℂ)) := by
  have hzero : coeff c 0 = 0 := by simp [coeff, shifted]
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [LSeries.term_def₀ hzero, Complex.cpow_def_of_ne_zero hn,
    ← Complex.natCast_log, mul_comm _ (-s)]
  simp only [coeff, shifted, Nat.cast_add, Nat.cast_one]

variable {c : ℕ → ℝ} {H : ℂ → ℂ}

/-- Under the shift the L-series has exactly the given value in the open half-plane. -/
theorem hasSum_shifted (hexp : Expansion c H) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (coeff c) s (H s) := by
  unfold LSeriesHasSum
  rw [← hasSum_nat_add_iff' 1]
  simpa only [Finset.sum_range_one, LSeries.term_zero, sub_zero, term_succ] using hexp s hs

theorem summable_nterm (hexp : Expansion c H) (σ : ℝ) (hσ : 1 < σ) :
    Summable (nterm (coeff c) σ) := by
  have h := (hasSum_shifted hexp (s := (σ : ℂ)) (by simpa using hσ)).LSeriesSummable
  simpa only [← nterm_eq_norm_term] using h.norm

/-- Continuity is derived on the open half-plane. Values of H on the line are free. -/
theorem continuous_expansion (hexp : Expansion c H) :
    ContinuousOn H {s : ℂ | 1 < s.re} := by
  have hab : LSeries.abscissaOfAbsConv (coeff c) ≤ ((1 : ℝ) : EReal) := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable ?_
    intro σ hσ
    exact (hasSum_shifted hexp (s := (σ : ℂ)) (by simpa using hσ)).LSeriesSummable
  have hL : ContinuousOn (LSeries (coeff c)) {s : ℂ | 1 < s.re} := by
    intro s hs
    have hlt : LSeries.abscissaOfAbsConv (coeff c) < (s.re : EReal) :=
      hab.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
    exact (LSeries_hasDerivAt (s := s) hlt).continuousAt.continuousWithinAt
  exact hL.congr fun s hs => (hasSum_shifted hexp (s := s) hs).LSeries_eq.symm

end GL2WienerIkehara
end
