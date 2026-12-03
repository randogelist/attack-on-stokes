import RHNative.FromCompactArithmetic
import RHNative.NonprincipalCompact
import NativeGRHHVR

namespace NativeGRHAmend

/-- Compact arithmetic supplies the critical-line property of each primitive
character, including the primitive principal character at modulus one. -/
theorem primitiveLineFromCompact (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hp : χ.IsPrimitive) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 := by
  by_cases hχ : χ = 1
  · subst χ
    have hq : 1 = q := by
      simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] using hp
    subst q
    exact (CayleyGRHClosure.MOD_ONE_DIRICHLET_RH_IFF_MATHLIB_RH.mpr
      RHNative.riemannHypothesis_fromCompactArithmetic) s ⟨hz, h0, h1⟩
  · exact RHNative.nonprincipal_zeros_on_line_fromCompact χ hχ s h0 h1 hz

/-- Baseline using the original compact arithmetic and the native HVR closure. -/
theorem verifiedCompactGRH : CayleyGRHStrong.TextbookGeneralizedRiemannHypothesis := by
  apply NativeGRHHVR.textbookGRH_of_slitZeroFree
  apply NativeGRHHVR.slitZeroFree_of_primitiveRightNonvanishing
  intro q _ χ hp s hs h1 hz
  exact (ne_of_gt hs) (primitiveLineFromCompact q χ hp s (lt_trans (by norm_num) hs) h1 hz)

theorem verifiedCompactZero (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (h0 : 0 < s.re) (h1 : s.re < 1) (hz : DirichletCharacter.LFunction χ s = 0) :
    s.re = 1 / 2 := verifiedCompactGRH q χ s ⟨hz, h0, h1⟩

end NativeGRHAmend

#print axioms NativeGRHAmend.verifiedCompactGRH
#print axioms NativeGRHAmend.verifiedCompactZero
