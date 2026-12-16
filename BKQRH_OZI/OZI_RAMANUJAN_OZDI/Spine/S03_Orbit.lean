import OZI_RAMANUJAN_OZDI.Spine.S02_Arithmetic
/- Paper endpoints: exact differential deletion, weighted Taylor descent,
 prime-tail Zariski density, character approximation. No numerical
 specialization invariance follows from orbit density. -/
namespace OZI_RAMANUJAN_OZDI
theorem nonvanishing_of_orbit_transport {P S : Type*} [Zero P]
    (base : P → ℂ) (orbit : S → P → ℂ)
    (hDense : ∀ p : P, p ≠ 0 → ∃ s : S, orbit s p ≠ 0)
    (hTransport : ∀ p : P, base p = 0 → ∀ s : S, orbit s p = 0) :
    ∀ p : P, p ≠ 0 → base p ≠ 0 := by
  intro p hp hz
  obtain ⟨s, hs⟩ := hDense p hp
  exact hs (hTransport p hz s)
end OZI_RAMANUJAN_OZDI
