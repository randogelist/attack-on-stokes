import RHNative.CompactPrimeError
import Lib.General.NumberTheory.ZeroSymmetry

/-! Nonprincipal Dirichlet characters at every positive modulus. The
auxiliary modulus and prime class argument are adapted from the compact
project's `New/Main.lean` at fa8ae3c46bc29e3407050bc5b4aa0c1ae51ebd72.
The prime-error estimate used below comes from the compact arithmetic cut. -/

namespace RHNative

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

/-- The compact prime-error bound excludes every nonprincipal L-function zero
strictly to the right of the critical line. -/
theorem nonprincipal_right_nonvanishing_fromCompact {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 1 / 2 < s.re) : DirichletCharacter.LFunction χ s ≠ 0 := by
  intro zero
  set ε := (s.re ⊓ 1 - 2⁻¹) / 51
  have induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) s = 0 := by
    have hn : χ.changeLevel (dvd_mul_left q 18480) ≠ 1 :=
      hχ ∘ (changeLevel_eq_one_iff (dvd_mul_left q 18480)).mp
    rw [entireL, if_neg hn, LFunction_changeLevel (dvd_mul_left q 18480) χ (.inl hχ),
      zero, zero_mul]
  refine entireL_ne_zero_of_primeError_le (β := 8 * ε + 2⁻¹) (by grind)
    (.of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)]) :
      IsUnit (9240 * q - 1 : ZMod (_ * q))) (fun d h ↦ ?_) s (by grind) _ induced
  let P := Parameters.mk _ d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, h]; norm_cast; simp [↓natCast_eq_zero_iff, ← mul_assoc,
      mul_dvd_mul_iff_right])
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
    CompactPrimeError.eventually_primeError_le_rpow P (by grind)⟩

/-- Functional-equation reflection gives the critical-line conclusion for
nonprincipal characters, including imprimitive ones. -/
theorem nonprincipal_zeros_on_line_fromCompact {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 := by
  apply le_antisymm
  · exact le_of_not_gt fun hr => nonprincipal_right_nonvanishing_fromCompact χ hχ s hr hz
  · apply le_of_not_gt
    intro hl
    have hs1 : s ≠ 1 := fun h => (ne_of_lt h1) (by simp [h])
    have hgamma : χ.gammaFactor s ≠ 0 := by
      unfold DirichletCharacter.gammaFactor
      split
      · exact Complex.Gammaℝ_ne_zero_of_re_pos h0
      · apply Complex.Gammaℝ_ne_zero_of_re_pos
        rw [Complex.add_re, Complex.one_re]
        linarith
    have hreflect := (LFunction_one_sub_eq_zero χ s (ne_of_gt h0) hs1 hz).resolve_left hgamma
    have hχinv : χ⁻¹ ≠ 1 := hχ ∘ inv_eq_one.mp
    have hright : 1 / 2 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    exact nonprincipal_right_nonvanishing_fromCompact χ⁻¹ hχinv (1 - s) hright hreflect

end RHNative
