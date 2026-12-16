import OZI_RAMANUJAN_OZDI.Spine.S03_Orbit
open Filter Topology
namespace OZI_RAMANUJAN_OZDI
open BKQ
open BKQRH_OZDI.FourierCertificate
/- Paper endpoints: localized energy limit, quadratic Euler remainder,
 conditional mean and variance asymptotics. Not native verified. -/
theorem ozdi_of_localized_energy (E : Probe → ℕ → ℝ)
    (hLimit : ∀ P : Probe, Tendsto (E P) atTop (𝓝 (‖value P‖ ^ 2)))
    (hLower : ∀ P : Probe, P ≠ 0 → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n in atTop, ε ≤ E P n) : OZDI.Statement := by
  unfold OZDI.Statement AlgebraicIndependent
  intro P Q h
  by_contra hn
  have hz : value (P-Q) = 0 := by
    unfold value
    rw [map_sub, h, sub_self]
  obtain ⟨ε, hε, hb⟩ := hLower (P-Q) (sub_ne_zero.mpr hn)
  have hle := ge_of_tendsto (hLimit (P-Q)) hb
  simp [hz] at hle
  linarith
end OZI_RAMANUJAN_OZDI
