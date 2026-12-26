import Statements
import RHNative.ZeroExclusion

/-!
Separate the primitive conductor-one contribution from the higher conductors.
This module needs neither the radial estimate nor a GRH proof.
-/

set_option autoImplicit false

namespace RHRedPrimeRoot.HigherDirichlet

abbrev HigherDirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction χ s = 0 → s.re = (1 : ℝ) / 2

namespace Spine

theorem primitive_ne_one {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) : χ ≠ 1 := by
  intro he
  subst χ
  have hc : 1 = q := by
    simpa only [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_one] using hp
  exact (ne_of_lt hq) hc

theorem conductor_one (hr : _root_.RiemannHypothesis)
    (χ : DirichletCharacter ℂ 1) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 := by
  rw [DirichletCharacter.LFunction_modOne_eq] at hz
  refine hr s hz ?_ ?_
  · rintro ⟨n, hn⟩
    have he : s.re = -2 * ((n : ℝ) + 1) := by
      rw [hn]
      norm_num [Complex.mul_re]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro hs
    rw [hs, Complex.one_re] at h1
    exact lt_irrefl _ h1

theorem rh_of_primitive (h : PrimitiveDirichletLZerosOnLine) :
    _root_.RiemannHypothesis := by
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro s hs h1 hz
  have h0 : 0 < s.re := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hs
  have he := h 1 (1 : DirichletCharacter ℂ 1)
    DirichletCharacter.isPrimitive_one_level_one s h0 h1 (by simpa using hz)
  exact (ne_of_gt hs) he

theorem primitive_iff_split :
    PrimitiveDirichletLZerosOnLine ↔
      _root_.RiemannHypothesis ∧ HigherDirichletGRH := by
  constructor
  · intro h
    refine ⟨rh_of_primitive h, ?_⟩
    intro q _ _ χ hp
    exact h q χ hp
  · rintro ⟨hr, hd⟩ q inst χ hp s h0 h1 hz
    have hn : q ≠ 0 := NeZero.ne q
    by_cases h : q = 1
    · subst q
      exact conductor_one hr χ s h0 h1 hz
    · exact hd q (by omega) χ hp s h0 h1 hz

end Spine

end RHRedPrimeRoot.HigherDirichlet
