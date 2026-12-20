import AttackOnTPC.RHTPC.Spine.MellinRates

/-!
# Bounded coefficients on the real expansion disk

A first-order recurrence with contraction factor r / ‖s‖ preserves
uniform boundedness when the forcing term is bounded. Apply this twice
after discarding the factor n + 2 in the row for the derivative.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def linStep (s : ℂ) (r : ℝ) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  s * u (n+1) - (r:ℂ) * u n

theorem bounded_of_linStep {s : ℂ} {r : ℝ} {u : ℕ → ℂ} (hr : 0 < r) (hs : r < ‖s‖)
    (h : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ‖linStep s r u n‖ ≤ D) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ‖u n‖ ≤ D := by
  obtain ⟨D, hD, hstep⟩ := h
  let M := max ‖u 0‖ (D / (‖s‖ - r))
  have hd := sub_pos.mpr hs
  have hM : D / (‖s‖ - r) ≤ M := le_max_right _ _
  have hcap : D ≤ M * (‖s‖ - r) := (div_le_iff₀ hd).mp hM
  refine ⟨M, (div_pos hD hd).trans_le hM, ?_⟩
  intro n
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih =>
    have hnext : ‖s‖ * ‖u (n+1)‖ ≤ ‖s‖ * M := by
      calc
        ‖s‖ * ‖u (n+1)‖ = ‖linStep s r u n + (r:ℂ) * u n‖ := by
          rw [linStep, sub_add_cancel, norm_mul]
        _ ≤ ‖linStep s r u n‖ + ‖(r:ℂ) * u n‖ := norm_add_le _ _
        _ ≤ D + r * M := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
          exact add_le_add (hstep n) (mul_le_mul_of_nonneg_left ih hr.le)
        _ ≤ ‖s‖ * M := by nlinarith only [hcap]
    exact le_of_not_gt fun hgt => (not_lt_of_ge hnext)
      (mul_lt_mul_of_pos_left hgt (hr.trans hs))

def poleRow (s : ℂ) (r : ℝ) (u : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((n:ℂ)+2) * linStep s r (linStep (s+1) r u) n

theorem bounded_of_poleRow {s : ℂ} {r : ℝ} {u : ℕ → ℂ}
    (hr : 0 < r) (hs : r < ‖s‖) (hs' : r < ‖s+1‖)
    (h : ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ‖poleRow s r u n‖ ≤ D) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ‖u n‖ ≤ D := by
  apply bounded_of_linStep hr hs'
  apply bounded_of_linStep hr hs
  obtain ⟨D, hD, hrow⟩ := h
  refine ⟨D, hD, fun n => ?_⟩
  have hw : 1 ≤ ‖(n:ℂ)+2‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    have he : ((n:ℂ)+2).re = (n:ℝ)+2 := by simp
    rw [he]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hn := hrow n
  rw [poleRow, norm_mul] at hn
  exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans hn

end AttackOnTPC.RHTPC
