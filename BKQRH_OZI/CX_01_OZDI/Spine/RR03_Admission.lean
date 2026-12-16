import CX_01_OZDI.Spine.RR02_SpectralEnergy
noncomputable section
namespace CX01OZDI
def RRMinimalBounded : Prop := ∀ p : Poly, RRMinimal p → RRLocalBounded p

def RRMinimalDualHB (S : ℂ → ℂ) : Prop :=
  ∀ p : Poly, RRMinimal p →
    WeakHB (fun z => S z * (1 + Complex.I * PFunctional p z)) ∧
    WeakHB (fun z => S z * (1 - Complex.I * PFunctional p z))

theorem rr_minimal_bounded_iff_ozdi : RRMinimalBounded ↔ OZDI.Statement := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨p, hp⟩ := rr_minimal_exists hn
    obtain ⟨n, hne⟩ := rr_minimal_coefficient p hp
    exact hne (rr_local_coefficient_zero p (h p hp) n)
  · intro h p hp
    exact False.elim (hp.1 (relation_zero_of_ozdi h p hp.2.1))

theorem rr_minimal_dual_of_full (S : ℂ → ℂ) (h : DualWeakHB S) :
    RRMinimalDualHB S := fun p hp => h p hp.2.1

-- Explicit analytic adapter: not an axiom, not discharged in this candidate.
def RRHBAdapter (S : ℂ → ℂ) : Prop := RRMinimalDualHB S → RRMinimalBounded

theorem rr_dual_iff_ozdi (S : ℂ → ℂ) (hS : ∀ z, reflect S z = S z)
    (ha : RRHBAdapter S) : DualWeakHB S ↔ OZDI.Statement :=
  ⟨fun h => rr_minimal_bounded_iff_ozdi.mp (ha (rr_minimal_dual_of_full S h)),
   dual_weak_hb_of_ozdi S hS⟩
end CX01OZDI
