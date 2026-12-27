import EmporerGRH.Spine.Compact
import EmporerGRH.Spine.Tags

/-! The primitive Dirichlet windows occupy the positive rows.
Row zero carries the union of the five remaining zero predicates. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet

open TheEndOfRH

def residualCert (F : RHFamilyData) : DiskCertificates :=
  { certificate true with marked := remaining F }

def root (F : RHFamilyData) : Prop :=
  UNIVERSAL_RH (canonicalDownwardFamily literalDirichletFamily
    { F with dedekind := literalDedekindFamily })

/-- This equivalence only uses the two statement reductions. -/
theorem residual_line (F : RHFamilyData) :
    root F ↔ (residualCert F).location.Line := by
  rw [root, root_split, primitive_cert]
  change ((∀ z : ℂ, False ∨ Zeros true z → z.re = 1/2) ∧ Line (remaining F)) ↔
    (∀ z : ℂ, remaining F z ∨ Zeros true z → z.re = 1/2)
  constructor
  · rintro ⟨hd,hr⟩ z (hm | hz)
    · exact hr z hm
    · exact hd z (Or.inr hz)
  · intro h
    refine ⟨?_, fun z hz => h z (Or.inl hz)⟩
    rintro z (hf | hz)
    · exact hf.elim
    · exact h z (Or.inr hz)

/-- Only here is the primitive factor discharged by the compact theorem. -/
theorem root_iff_remaining (F : RHFamilyData) : root F ↔ Line (remaining F) := by
  rw [root, root_split, primitive_cert]
  exact ⟨fun h => h.2, fun h => ⟨compact_line true, h⟩⟩

/-- Changing the marking leaves all positive-row counts intact. -/
theorem residual_flags (F : RHFamilyData) (j : ℕ) :
    (residualCert F).location.flags (j+1) = false := by
  change (certificate true).location.flags (j+1) = false
  exact (certificate true).location.flags_iff.mp (compact_line true) (j+1)

/-- Permanence rules out a transient positive hit even before stabilization. -/
theorem residual_rows (F : RHFamilyData) (j N : ℕ) :
    (residualCert F).location.rows (j+1) N = false := by
  cases h : (residualCert F).location.rows (j+1) N with
  | false => rfl
  | true =>
    have hit := flag_of_hit (residualCert F).rows_mono (residualCert F).location.stabilizes h
    rw [residual_flags F j] at hit
    contradiction

#print axioms residual_line
#print axioms root_iff_remaining
#print axioms residual_flags
#print axioms residual_rows

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
end
