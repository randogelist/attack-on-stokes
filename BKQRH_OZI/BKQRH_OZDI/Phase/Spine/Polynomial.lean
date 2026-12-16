import BKQRH_OZDI.Phase.Spine.Stability
namespace BKQRH_OZDI.Phase
abbrev Probe := MvPolynomial (ℕ × ℕ) ℚ
noncomputable def value (P : Probe) : ℂ :=
  MvPolynomial.aeval OZDI.jet P
def CX_PHASE_CERTIFICATE : Prop :=
  ∀ P : Probe, P ≠ 0 →
    ∃ (S : ℂ → ℂ) (T : ℂ) (e : ℝ),
      S 0 = 1 ∧ ‖S (value P) - T‖ ≤ e ∧ e < ‖1 - T‖
theorem probe_nonzero (hc : CX_PHASE_CERTIFICATE)
    (P : Probe) (hp : P ≠ 0) : value P ≠ 0 := by
  obtain ⟨S, T, e, hz, hs, hg⟩ := hc P hp
  exact finite_certificate (value P) S T e hz hs hg
theorem statement_of_certificate (hc : CX_PHASE_CERTIFICATE) :
    OZDI.Statement := by
  change Function.Injective (MvPolynomial.aeval OZDI.jet)
  intro P Q he
  by_contra hn
  have hp : P - Q ≠ 0 := sub_ne_zero.mpr hn
  apply probe_nonzero hc (P - Q) hp
  change MvPolynomial.aeval OZDI.jet (P - Q) = 0
  rw [map_sub, he, sub_self]
end BKQRH_OZDI.Phase
