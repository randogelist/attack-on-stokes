import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.ActualZetaPackets_uncompiled

set_option autoImplicit false
noncomputable section

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Canonical directional pressure upper law on every active high shell. -/
def CanonicalUpperPressureLaw : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ Y shell : ℕ, ∀ negative : Bool,
      N ≤ Y →
      upperShellActive Y shell →
      canonicalMontgomeryCriticalFamily.directionalPressureLoss
          (.upperShell Y shell negative) ≤
        ε * (upperShellRequest Y shell negative).scale

/--
Canonical positive-face law.  The threshold may depend on the fixed critical
time slack, exactly matching the quantifier structure needed for the sharp
lower extremum.
-/
def CanonicalPositiveFacePressureLaw : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ slack : ℕ,
      ∃ N : ℕ, ∀ H : ℕ,
        N ≤ H →
        positiveFaceActive H →
        canonicalMontgomeryCriticalFamily.directionalPressureLoss
            (.positiveFace slack H) ≤
          ε * (positiveFaceRequest slack H).scale

theorem canonicalWA07_to_upper
    (h : CanonicalWA07) :
    CanonicalUpperPressureLaw := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε .upper
  refine ⟨N, ?_⟩
  intro Y shell negative hY hactive
  exact hN (.upperShell Y shell negative) rfl hactive hY

theorem canonicalWA07_to_positiveFace
    (h : CanonicalWA07) :
    CanonicalPositiveFacePressureLaw := by
  intro ε hε slack
  obtain ⟨N, hN⟩ := h ε hε (.positiveFace slack)
  refine ⟨N, ?_⟩
  intro H hH hactive
  exact hN (.positiveFace slack H) rfl hactive hH

/-- Exact sector decomposition of the singular canonical root. -/
theorem canonicalWA07_iff_sector_laws :
    CanonicalWA07 ↔
      CanonicalUpperPressureLaw ∧ CanonicalPositiveFacePressureLaw := by
  constructor
  · intro h
    exact ⟨canonicalWA07_to_upper h, canonicalWA07_to_positiveFace h⟩
  · rintro ⟨hUpper, hFace⟩
    intro ε hε regime
    cases regime with
    | upper =>
        obtain ⟨N, hN⟩ := hUpper ε hε
        refine ⟨N, ?_⟩
        intro i hiReg hiActive hiN
        cases i with
        | upperShell Y shell negative =>
            exact hN Y shell negative hiN hiActive
        | positiveFace slack H =>
            simp [CriticalIndex.regime] at hiReg
    | positiveFace slack =>
        obtain ⟨N, hN⟩ := hFace ε hε slack
        refine ⟨N, ?_⟩
        intro i hiReg hiActive hiN
        cases i with
        | upperShell Y shell negative =>
            simp [CriticalIndex.regime] at hiReg
        | positiveFace slack' H =>
            have hs : slack' = slack := by
              simpa [CriticalIndex.regime] using hiReg
            subst slack'
            exact hN H hiN hiActive

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
