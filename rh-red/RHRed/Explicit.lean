import RHRed.Error
import RHRed.PrimeBase

/-! Specialize the finite explicit formula at modulus one. Choose a
    single height T for the entire integration interval [T,X]. -/

noncomputable section
namespace RHRed.Box

open GRHReorg.SignedLandau Formalism.MainNotions.GlobalTheoryTheory

private theorem centered (u : ℝ) :
    psi0 principal u = (classPsi 1 u : ℂ) - (u : ℂ) := by
  rw [psi0, if_pos (show principal = 1 from rfl), classPsi, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos (show j % 1 = 1 % 1 by omega),
    show (j : ZMod 1) = 1 from Subsingleton.elim _ _, map_one, mul_one]

/-- At every u in the selected interval, the one-sided deficit is
controlled by a real constant and a finite sum of real oscillations. -/
theorem deficit_envelope :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 4 ≤ X → ∃ T : ℝ, ∃ hT : 2 ≤ T,
      T ≤ X ∧ T ^ 2 ≤ X * Real.sqrt X ∧ ∀ u : ℝ, T ≤ u → u ≤ X →
        u - classPsi 1 u ≤ C * Real.sqrt X +
          ∑ z ∈ (zeros_finite hT).toFinset, (wave z u).re := by
  classical
  obtain ⟨A, hA, hf⟩ := GlobalTheory.ExplicitFormula.truncated_explicit_formula
  let S : ℝ := ∑ᶠ z ∈ zeros 1, mult z / ‖z‖
  obtain ⟨C, hC, hbudget⟩ := error_budget A S hA.le
  refine ⟨C, hC, ?_⟩
  intro X hX
  obtain ⟨T, hT, hTX, hs, hb⟩ := hbudget X hX
  refine ⟨T, hT, hTX, hs, ?_⟩
  intro u hTu hu
  have h := (hf 1 principal primitive_one u T hT hTu).2
  have h' : ‖psi0 principal u + ∑ᶠ z ∈ zeros T, wave z u‖ ≤
      A * (u * Real.log (u*T) ^ 2 / T + Real.log u + S) := by
    simpa only [Nat.cast_one, one_mul, S, zeros, wave, mult, Complex.ofReal_natCast] using h
  rw [centered, finsum_mem_eq_finite_toFinset_sum _ (zeros_finite hT)] at h'
  have hl := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (h'.trans (hb u hTu hu)))
  rw [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, Complex.re_sum] at hl
  linarith only [hl]

end RHRed.Box
end
