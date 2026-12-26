import RHRedPrimeRoot.HigherDirichlet.Spine.Conductor
import RHRedPrimeRoot.Spine.Radial
import Lib.General.NumberTheory.ZeroSymmetry

/-!
The arithmetic estimate at the enlarged level for each fixed modulus.
The parameters and change-of-level argument adapt the project's
RHNative/NonprincipalCompact.lean and compact-4330 New/Main.lean.
Compact source attribution: Levent Alpöge with Claude, copyright 2026
Anthropic, PBC, Apache 2.0. See the upstream LICENSE and NOTICE.
Changes: a fixed-q input, a strip-only epsilon choice, and a direct
attachment to RHRedPrimeRoot.radial_eventual before the fixed-level cut.
-/

set_option autoImplicit false

namespace RHRedPrimeRoot.HigherDirichlet.Spine

open DirichletCharacter Real Finset Filter Data Parameters ZMod Module

/-- Keep the full auxiliary level until the character is fixed. -/
def ScaledBound (q : ℕ) : Prop :=
  ∀ P : Parameters, P.N₀ = 18480 * q →
    ∀ ε : ℝ, 0 < ε / 6 ∧ ε < 1 / 100 →
      ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1)

theorem scaled_from_radial (q : ℕ) : ScaledBound q := by
  intro P _ ε hε
  exact RHRedPrimeRoot.radial_eventual P hε

/-- Induce a hypothetical zero to level 18480 q and apply the one-sided criterion. -/
theorem right_of_scaled {q : ℕ} [NeZero q] (bound : ScaledBound q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) (hs : 1 / 2 < s.re) (h1 : s.re < 1) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  intro hz
  let ε : ℝ := (s.re - 1 / 2) / 51
  have he : 0 < ε / 6 ∧ ε < 1 / 100 := by
    dsimp [ε]
    constructor <;> linarith
  have hb : (1 : ℝ) / 2 < 8 * ε + (2 : ℝ)⁻¹ := by dsimp [ε]; linarith
  have hgap : 8 * ε + (2 : ℝ)⁻¹ < s.re := by dsimp [ε]; linarith
  have lifted : entireL (χ.changeLevel (dvd_mul_left q 18480)) s = 0 := by
    have hn : χ.changeLevel (dvd_mul_left q 18480) ≠ 1 :=
      hχ ∘ (changeLevel_eq_one_iff (dvd_mul_left q 18480)).mp
    rw [entireL, if_neg hn, LFunction_changeLevel (dvd_mul_left q 18480) χ (.inl hχ),
      hz, zero_mul]
  have hu : IsUnit (9240 * q - 1 : ZMod (18480 * q)) :=
    .of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)])
  refine entireL_ne_zero_of_primeError_le hb hu (fun d hd ↦ ?_) s hgap _ lifted
  let P := Parameters.mk (18480 * q) d ⟨q, rfl⟩ d.2 (by
    simp [← natCast_eq_zero_iff, hd]
    norm_cast
    simp [↓natCast_eq_zero_iff, ← mul_assoc, mul_dvd_mul_iff_right])
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
    bound P rfl ε he⟩

/-- Reflect the left half of the strip using the inverse character. -/
theorem line_of_scaled {q : ℕ} [NeZero q] (bound : ScaledBound q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 := by
  apply le_antisymm
  · exact le_of_not_gt fun h => right_of_scaled bound χ hχ s h h1 hz
  · apply le_of_not_gt
    intro h
    have hs1 : s ≠ 1 := fun e => (ne_of_lt h1) (by simp [e])
    have hg : χ.gammaFactor s ≠ 0 := by
      unfold DirichletCharacter.gammaFactor
      split
      · exact Complex.Gammaℝ_ne_zero_of_re_pos h0
      · apply Complex.Gammaℝ_ne_zero_of_re_pos
        rw [Complex.add_re, Complex.one_re]
        linarith
    have href := (LFunction_one_sub_eq_zero χ s (ne_of_gt h0) hs1 hz).resolve_left hg
    have hl : 1 / 2 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hu : (1 - s).re < 1 := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    exact right_of_scaled bound χ⁻¹ (hχ ∘ inv_eq_one.mp) (1 - s) hl hu href

theorem higher_of_scaled (bound : ∀ q : ℕ, 1 < q → ScaledBound q) :
    HigherDirichletGRH := by
  intro q _ hq χ hp
  exact line_of_scaled (bound q hq) χ (primitive_ne_one hq χ hp)

end RHRedPrimeRoot.HigherDirichlet.Spine
