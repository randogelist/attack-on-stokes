import Ramanujanse.T3Liouville.Restart.main
import SingularClosure.EnstrophyAbsorption
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Uniform enstrophy from the native action bound

The derivative of the payment is D²/ν³. Multiplying D by exp(−C paid)
cancels the cubic upper bound on its derivative. No division by D is needed.
-/

noncomputable section
set_option autoImplicit false
open Filter Set SingularClosure MethbokeAddon.EhrenfestObstruction AttackOnStokes.XRegular

namespace T3Liouville.Converse

private theorem diss_le_exp_payment {D P : ℝ → ℝ} {ν C : ℝ}
    (hD : ContinuousOn D (Ici 0)) (hP : ContinuousOn P (Ici 0)) (hP0 : P 0 = 0)
    (hpay : ∀ s : ℝ, 0 < s → HasDerivAt P (D s ^ 2 / ν ^ 3) s)
    (hcubic : ∀ s : ℝ, 0 < s → ∃ d : ℝ, HasDerivAt D d s ∧ d ≤ C / ν ^ 3 * D s ^ 3)
    (t : ℝ) (ht : 0 ≤ t) :
    D t ≤ D 0 * Real.exp (C * P t) := by
  let F : ℝ → ℝ := fun s => D s * Real.exp ((-C) * P s)
  have hcont : ContinuousOn F (Ici 0) :=
    hD.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hP))
  have hd : ∀ s ∈ interior (Ici (0 : ℝ)), ∃ r : ℝ, HasDerivAt F r s ∧ r ≤ 0 := by
    rw [interior_Ici]
    intro s hs
    have hs' : 0 < s := hs
    obtain ⟨d, hder, hle⟩ := hcubic s hs'
    have hraw : HasDerivAt F
        (d * Real.exp ((-C) * P s) +
          D s * (Real.exp ((-C) * P s) * ((-C) * (D s ^ 2 / ν ^ 3)))) s :=
      hder.mul ((hpay s hs').const_mul (-C)).exp
    refine ⟨_, hraw, ?_⟩
    calc
      _ = (d - C / ν ^ 3 * D s ^ 3) * Real.exp ((-C) * P s) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (Real.exp_pos _).le
  have hm : AntitoneOn F (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont ?_ ?_
    · intro s hs
      obtain ⟨_, hr, _⟩ := hd s hs
      exact hr.differentiableAt.differentiableWithinAt
    · intro s hs
      obtain ⟨_, hr, hle⟩ := hd s hs
      exact hr.deriv.trans_le hle
  have hb : D t * Real.exp ((-C) * P t) ≤ D 0 := by
    simpa only [F, hP0, mul_zero, Real.exp_zero, mul_one] using
      hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv] at hb
  exact (div_le_iff₀ (Real.exp_pos _)).mp hb

/-- At fixed viscosity and radius the same bound works for every datum,
every spherical cutoff, and every nonnegative time. -/
theorem uniform_diss (ν : ℝ) (hν : 0 < ν) (hnse : NSE_B ν) (R : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ (a : SmoothDatum) (n : ℕ), canonicalD ν hν a n 0 ≤ R ^ 2 →
      ∀ t : ℝ, 0 ≤ t → canonicalD ν hν a n t ≤ M := by
  obtain ⟨C, hC, hcubic⟩ := GALERKIN_COEFFICIENT_ENSTROPHY_INEQUALITY
  obtain ⟨B, _, hbudget⟩ := UNIFORM_ACTION_OF_NSE_B_NATIVE hν hnse R hR
  refine ⟨R ^ 2 * Real.exp (C * B), mul_pos (pow_pos hR 2) (Real.exp_pos _), ?_⟩
  intro a n hinit t ht
  have hp : paid ν hν a n t ≤ B :=
    (paid_le_total ν hν a n t ht).trans (hbudget n a hinit)
  have hstep : ∀ s : ℝ, 0 < s → ∃ d : ℝ,
      HasDerivAt (canonicalD ν hν a n) d s ∧ d ≤ C / ν ^ 3 * canonicalD ν hν a n s ^ 3 := by
    intro s hs
    let g := canonicalFamily ν hν a n
    obtain ⟨d, hd, hle⟩ := hcubic ν hν a.val (n + 1) g s hs.le
    refine ⟨d, hd.hasDerivAt (Ici_mem_nhds hs), ?_⟩
    exact (le_add_of_nonneg_right
      (mul_nonneg hν.le (coefficientLaplacianSquare_nonneg (n + 1) (g.coeff s)))).trans hle
  have hbound := diss_le_exp_payment (ν := ν) (C := C) (canonicalD_continuousOn ν hν a n)
    (paid_continuous ν hν a n) (paid_zero ν hν a n) (paid_deriv ν hν a n) hstep t ht
  exact hbound.trans (mul_le_mul hinit (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hp hC.le)) (Real.exp_pos _).le (sq_nonneg _))

/-- On one smooth datum the payment up to the observation time controls
the terminal enstrophy uniformly over all cutoffs. -/
theorem payment_forces_bound (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (C : ℝ) :
    ∃ M : ℝ, ∀ (n : ℕ) (t : ℝ), 0 ≤ t → paid ν hν a n t ≤ C →
      canonicalD ν hν a n t ≤ M := by
  obtain ⟨R, _, hR⟩ := initial_ball ν hν a
  obtain ⟨K, hK, hcubic⟩ := GALERKIN_COEFFICIENT_ENSTROPHY_INEQUALITY
  refine ⟨R ^ 2 * Real.exp (K * C), ?_⟩
  intro n t ht hp
  have hinit : canonicalD ν hν a n 0 ≤ R ^ 2 := hR n
  have hstep : ∀ s : ℝ, 0 < s → ∃ d : ℝ,
      HasDerivAt (canonicalD ν hν a n) d s ∧ d ≤ K / ν ^ 3 * canonicalD ν hν a n s ^ 3 := by
    intro s hs
    let g := canonicalFamily ν hν a n
    obtain ⟨d, hd, hle⟩ := hcubic ν hν a.val (n + 1) g s hs.le
    refine ⟨d, hd.hasDerivAt (Ici_mem_nhds hs), ?_⟩
    exact (le_add_of_nonneg_right
      (mul_nonneg hν.le (coefficientLaplacianSquare_nonneg (n + 1) (g.coeff s)))).trans hle
  have hbound := diss_le_exp_payment (ν := ν) (C := K) (canonicalD_continuousOn ν hν a n)
    (paid_continuous ν hν a n) (paid_zero ν hν a n) (paid_deriv ν hν a n) hstep t ht
  exact hbound.trans (mul_le_mul hinit (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hp hK.le)) (Real.exp_pos _).le (sq_nonneg _))

end T3Liouville.Converse
end
