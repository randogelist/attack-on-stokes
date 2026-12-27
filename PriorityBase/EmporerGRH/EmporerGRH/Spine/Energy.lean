import EmporerGRH.Spine.Compact

/-! Exact energy of the binary location tape at every cutoff.
The rank sequence is arbitrary. No frequency or sampling law is needed. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet

theorem compact_frame_blank (p : Bool) (t n : ℕ) :
    frame (certificate p).location.rows t n = false :=
  (frame_blank (certificate p).rows_mono (certificate p).location.stabilizes t).mpr
    ((certificate p).location.flags_iff.mp (compact_line p)) n

theorem compact_sampled_zero (p : Bool) (rank : ℕ → ℕ) (l : ℕ) :
    sampled rank (certificate p).location l = 0 := by
  simp [sampled, compact_frame_blank]

theorem compact_tape_zero (p : Bool) (rank : ℕ → ℕ) (n : ℕ) :
    tape rank (certificate p).location n = 0 := by
  cases n <;> simp [tape, compact_sampled_zero]

theorem compact_entry_zero (p : Bool) (rank : ℕ → ℕ) (z : ℂ) :
    transform (tape rank (certificate p).location) z 0 1 = 0 := by
  change (∑' n : ℕ, ((dyad n : ℂ) * tape rank (certificate p).location n) /
    ((dyad n : ℂ) - z)) = 0
  simp [compact_tape_zero]

theorem compact_energy_zero (p : Bool) (rank : ℕ → ℕ) (X : ℕ) :
    sampleEnergy (tape rank (certificate p).location) X = 0 := by
  simp [sampleEnergy, compact_entry_zero]

#print axioms compact_entry_zero
#print axioms compact_energy_zero

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
end
