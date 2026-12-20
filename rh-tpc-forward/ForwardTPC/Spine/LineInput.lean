import PrimitiveCharacterRate
import RHNative.NonprincipalCompact

/-! RH supplies the principal case. Other characters use the separate
nonprincipal theorem from the compact arithmetic project. -/

set_option autoImplicit false
namespace AttackOnTPC.RHTPC

theorem primitiveLine_of_rh (hrh : _root_.RiemannHypothesis) :
    NativeCharacterRate.PrimitiveLine := by
  intro q _ χ hp s h0 h1 hz
  by_cases hχ : χ = 1
  · subst χ
    have hq : 1 = q := by
      simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] using hp
    subst q
    have hζ : riemannZeta s = 0 := by
      simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
    refine hrh s hζ ?_ ?_
    · rintro ⟨n,he⟩
      have he' : s = ((-2 * ((n:ℝ) + 1) : ℝ) : ℂ) := by simpa using he
      rw [he', Complex.ofReal_re] at h0
      linarith only [h0,Nat.cast_nonneg (α := ℝ) n]
    · intro he
      rw [he,Complex.one_re] at h1
      exact lt_irrefl _ h1
  · exact RHNative.nonprincipal_zeros_on_line_fromCompact χ hχ s h0 h1 hz

end AttackOnTPC.RHTPC
