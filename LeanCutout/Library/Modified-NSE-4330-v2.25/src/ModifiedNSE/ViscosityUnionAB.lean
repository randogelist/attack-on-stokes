import ModifiedNSE.PhysicalViscosityMonster
import ModifiedNSE.NativeBoxViscosity
import ModifiedNSE.SmallDataAB

/-! The arbitrary-dimensional physical viscosity union inside the NSE-A/NSE-B reduction. -/

set_option autoImplicit false

namespace ModifiedNSE
noncomputable section

/-- With the A/B link at the selected dimension and viscosity, whole-space
coverage is equivalent to periodic regularity for the data outside the proved
strict viscosity bound. No periodic front or approximation package is needed. -/
theorem nseA_iff_remaining_physical_data {d : ℕ} {ν : ℝ}
    (link : AllDimensions.NSE_A d ν ↔ AllDimensions.NSE_B d ν) :
    AllDimensions.NSE_A d ν ↔
      ∀ a : AllDimensions.PeriodicDatum d, ν ≤ ViscosityUnion.viscosityThreshold a.val →
        Periodic.Regular ν a.val := by
  apply link.trans
  constructor
  · intro hb a _
    exact hb a
  · intro remaining a
    by_cases h : ViscosityUnion.viscosityThreshold a.val < ν
    · exact regular_above_fourier_threshold a.val a.property ν h
    · exact remaining a (le_of_not_gt h)

/-- A failure of either universal assertion yields a periodic bad datum
whose weighted initial Fourier moment lies outside the proved regular class. -/
theorem not_nseA_iff_remaining_obstruction {d : ℕ} {ν : ℝ}
    (link : AllDimensions.NSE_A d ν ↔ AllDimensions.NSE_B d ν) :
    (¬ AllDimensions.NSE_A d ν) ↔
      ∃ a : AllDimensions.PeriodicDatum d, ν ≤ ViscosityUnion.viscosityThreshold a.val ∧
        ¬ Periodic.Regular ν a.val := by
  classical
  have h := nseA_iff_remaining_physical_data link
  constructor
  · intro hA
    by_contra hn
    apply hA
    apply h.mpr
    intro a ha
    by_contra hb
    exact hn ⟨a, ha, hb⟩
  · rintro ⟨a, ha, hb⟩ hA
    exact hb ((h.mp hA) a ha)

/-- Dimension-parametric version of the obstruction comparison. Every
periodic obstruction occurs outside the explicit Fourier regularity ball. -/
theorem nseab_equivalence_iff_large_fourier_obstruction (d : ℕ) (ν : ℝ) :
    (AllDimensions.NSE_A d ν ↔ AllDimensions.NSE_B d ν) ↔
      ((∃ a : Euclidean.Datum d, ¬ Euclidean.Regular ν a) ↔
       ∃ b : AllDimensions.PeriodicDatum d, ν ≤ ViscosityUnion.viscosityThreshold b.val ∧
         ¬ Periodic.Regular ν b.val) := by
  classical
  have hA : (¬ AllDimensions.NSE_A d ν) ↔
      ∃ a : Euclidean.Datum d, ¬ Euclidean.Regular ν a := by
    simp only [AllDimensions.NSE_A, Classical.not_forall]
  have hB : (¬ AllDimensions.NSE_B d ν) ↔
      ∃ b : AllDimensions.PeriodicDatum d, ν ≤ ViscosityUnion.viscosityThreshold b.val ∧
        ¬ Periodic.Regular ν b.val := by
    constructor
    · intro h
      change ¬ (∀ b : AllDimensions.PeriodicDatum d, Periodic.Regular ν b.val) at h
      obtain ⟨b, hb⟩ := Classical.not_forall.mp h
      exact ⟨b, le_of_not_gt (fun ht => hb (regular_above_fourier_threshold b.val b.property ν ht)), hb⟩
    · rintro ⟨b, _, hb⟩ hall
      exact hb (hall b)
  constructor
  · intro link
    exact hA.symm.trans ((not_congr link).trans hB)
  · intro bounds
    have hf := hA.trans (bounds.trans hB.symm)
    constructor
    · intro ha
      by_contra nb
      exact (hf.mpr nb) ha
    · intro hb
      by_contra na
      exact (hf.mp na) hb

/-- Physical viscosity coverage and its fixed-viscosity A/B obstruction
comparison, with the periodic failure localized by the Fourier estimate. -/
theorem monster_theorem_nseab (d : ℕ) :
    ((⋃ v : {ν : ℝ // 0 < ν}, {a : Physical.Field d | Periodic.Regular v.val a}) =
      ViscosityUnion.smoothData d) ∧
    ∀ ν : ℝ, 0 < ν →
      ((AllDimensions.NSE_A d ν ↔ AllDimensions.NSE_B d ν) ↔
        ((∃ a : Euclidean.Datum d, ¬ Euclidean.Regular ν a) ↔
          ∃ b : AllDimensions.PeriodicDatum d, ν ≤ ViscosityUnion.viscosityThreshold b.val ∧
            ¬ Periodic.Regular ν b.val)) :=
  ⟨monster_theorem_regular_all_dimensions d,
    fun ν _ => nseab_equivalence_iff_large_fourier_obstruction d ν⟩

end
end ModifiedNSE
