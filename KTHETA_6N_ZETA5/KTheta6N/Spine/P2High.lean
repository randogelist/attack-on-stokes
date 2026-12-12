import KTheta6N.Spine.NextHigh
import KTheta6N.Spine.NextMiddle
import KTheta6N.Spine.CHAIN_ZETA_5_IRRAT_CUSTOM_NEXT

/-!
# Conditional raw-determinant bridges for high primes

The results in this module have not been checked by Lean in this environment.
They do not establish the raw Gauss-valuation hypotheses: cancellation in the
high window and integrality beyond it are separate mathematical obligations.
-/

open Filter Polynomial
open scoped BigOperators

noncomputable section
namespace KTheta.P2High

/-- The frozen scalar has precisely the valuation already computed in
`NextMiddle`; zero is included in the definition of `VG`. -/
theorem scale_depth (n p : ℕ) [Fact p.Prime] :
    Apery.VG p (Family.scale n) (Normalization.Profile.sigma n p : ℚ) := by
  right
  exact le_of_eq (congrArg (fun z : ℤ => (z : ℚ))
    (NextMiddle.sigma_eq_scale_valuation n p))

/-- Any raw determinant bound transfers to the scaled polynomial, with the
explicit factorial-scale valuation added. -/
theorem F_gauss_of_delta (n p : ℕ) [Fact p.Prime] (b : ℤ)
    (hdelta : Apery.GV p (Family.delta n) (b : ℚ)) :
    Apery.GV p (Family.F n) ((Normalization.Profile.sigma n p + b : ℤ) : ℚ) := by
  change Apery.GV p (Polynomial.C (Family.scale n) * Family.delta n)
    ((Normalization.Profile.sigma n p + b : ℤ) : ℚ)
  have h := Apery.GV.C_mul (scale_depth n p) hdelta
  simpa only [Int.cast_add] using h

/-- Entrywise row and column budgets imply the required determinant budget.
Constructing these budgets and proving the entrywise bounds remains a
separate obligation, especially in classes requiring cancellation. -/
theorem delta_gauss_of_pencil_budgets (n p : ℕ) [Fact p.Prime]
    (row col : Fin (6*n) → ℚ) (b : ℤ)
    (hentry : ∀ i j, Apery.GV p (Family.pencil n i j) (row i + col j))
    (hbudget : (b : ℚ) ≤ (∑ i, row i) + ∑ j, col j) :
    Apery.GV p (Family.delta n) (b : ℚ) := by
  have h := Apery.det_GV (Family.pencil n) row col hentry
  exact (show Apery.GV p (Family.delta n) _ from h).mono hbudget

/-- In particular, p-integrality of every pencil entry implies p-integrality
of the raw determinant. -/
theorem delta_integral_of_pencil (n p : ℕ) [Fact p.Prime]
    (hentry : ∀ i j, Apery.GV p (Family.pencil n i j) 0) :
    Apery.GV p (Family.delta n) 0 := by
  have h := Apery.det_GV (Family.pencil n)
    (fun _ => 0) (fun _ => 0) (by
      intro i j
      simpa only [add_zero] using hentry i j)
  simpa [Family.delta] using h

/-- A raw determinant bound at the prescribed high charge is sufficient for
the full high-prime coefficient input. The raw bound remains a hypothesis. -/
theorem high_coefficients_of_raw
    (hraw : ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 3*n < p → p ≤ 12*n →
      Apery.GV p (Family.delta n) (Normalization.Profile.highRaw n p : ℚ)) :
    CustomChain.HighCoefficients := by
  filter_upwards [hraw, eventually_ge_atTop Normalization.Profile.localThreshold] with n hn ht
  intro p hp hhigh hp12 i
  letI : Fact p.Prime := ⟨hp⟩
  have hv := F_gauss_of_delta n p (Normalization.Profile.highRaw n p)
    (hn p hp hhigh hp12)
  have he : Normalization.Profile.L n p =
      Normalization.Profile.sigma n p + Normalization.Profile.highRaw n p := by
    rw [Normalization.Profile.frozen_L_high_window n p ht hhigh hp12]
    rfl
  rcases hv i with hz | hv
  · exact Or.inl hz
  · right
    rw [he]
    exact_mod_cast hv

/-- Eventual p-integrality of the raw determinant outside the pole range
implies the tail input. The raw determinant integrality is an explicit premise. -/
theorem tail_coefficients_of_raw
    (hraw : ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 12*n < p →
      Apery.GV p (Family.delta n) 0) : CustomChain.TailCoefficients := by
  filter_upwards [hraw, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro p hp htail i
  letI : Fact p.Prime := ⟨hp⟩
  have hs := Normalization.Profile.frozen_sigma_after_twelve n p hn1 hp htail
  have hv : Apery.GV p (Family.F n) 0 := by
    have h := F_gauss_of_delta n p 0 (hn p hp htail)
    simpa only [hs, add_zero, Int.cast_zero] using h
  rcases hv i with hz | hv
  · exact Or.inl hz
  · right
    exact_mod_cast hv

end KTheta.P2High
end
