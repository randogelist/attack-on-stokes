import URHCXReciprocal.Spine.Cutoff
import URHCXReciprocal.Spine.Readout
import URHCXReciprocal.Spine.FirstField
import URHCXReciprocal.Spine.Separation

set_option autoImplicit false
noncomputable section
namespace URHCXSpine.Reciprocal
open LanglandsAssembly TheEndOfRH

/-!
# Reciprocal arithmetic criterion for full URH

Prelean. For the intended reading, fix the full arithmetic universe, the
true completed marks, the actual Euler coefficients and the plan first.
The finite sum alone carries no information about an unrelated family.
-/

variable {T : Tower} {F : Families T} {R : Registry F}

/-- Forward implication. Neither RegularGrowth nor ReverseReadout is needed. -/
theorem urh_of_reciprocal {rows : ℕ → Test}
    (U : UniversalCompletedLFamily) (L : Occurrence R U)
    (P : Plan R rows) (marks : L.Readout)
    (a : ∀ i, Expansion (rows i)) (codes : ∀ i, Rounded (rows i))
    (poles : ∀ i, PoleGrowth (a i))
    (cx1 : CX_ARITHMETIC_CI_RUN) (packet : CX_REC rows) :
    UNIVERSAL_RH U := by
  have detect := fun i => detects_of_pole (a i) (codes i) (poles i)
  have order : OrderBound rows := packet_order detect packet
  exact stage8 L marks (components_of_transfer P cx1 (transfers_of_order order))

/-- The arithmetic condition follows from the genuine marked-zero law
under separate reverse identification and regular expansion estimates. -/
theorem reciprocal_of_urh {rows : ℕ → Test} {U : UniversalCompletedLFamily}
    (a : ∀ i, Expansion (rows i)) (codes : ∀ i, Rounded (rows i))
    (regular : ∀ i, RegularGrowth (a i))
    (reverse : ReverseReadout rows U) (law : UNIVERSAL_RH U) :
    CX_REC rows :=
  packet_of_quiet (quiet_of_urh a codes regular reverse law)

/-- Relative equivalence for a fixed independently exhaustive sequence
of necessary comparisons. -/
theorem urh_iff_reciprocal {rows : ℕ → Test}
    (U : UniversalCompletedLFamily) (L : Occurrence R U)
    (P : Plan R rows) (marks : L.Readout)
    (a : ∀ i, Expansion (rows i)) (codes : ∀ i, Rounded (rows i))
    (poles : ∀ i, PoleGrowth (a i)) (regular : ∀ i, RegularGrowth (a i))
    (reverse : ReverseReadout rows U) (cx1 : CX_ARITHMETIC_CI_RUN) :
    UNIVERSAL_RH U ↔ CX_REC rows :=
  ⟨reciprocal_of_urh a codes regular reverse,
   urh_of_reciprocal U L P marks a codes poles cx1⟩

/-- This version requires no countable enumeration of the row type. -/
theorem urh_iff_all_packets {ι : Type*} {rows : ι → Test}
    (U : UniversalCompletedLFamily) (L : Occurrence R U)
    (P : Plan R rows) (marks : L.Readout)
    (a : ∀ i, Expansion (rows i)) (codes : ∀ i, Rounded (rows i))
    (poles : ∀ i, PoleGrowth (a i)) (regular : ∀ i, RegularGrowth (a i))
    (reverse : ReverseReadout rows U) (cx1 : CX_ARITHMETIC_CI_RUN) :
    UNIVERSAL_RH U ↔ CX_ALL rows := by
  constructor
  · intro law
    exact all_of_quiet (quiet_of_urh a codes regular reverse law)
  · intro packets
    have detect := fun i => detects_of_pole (a i) (codes i) (poles i)
    have order := order_of_all detect packets
    exact stage8 L marks (components_of_transfer P cx1 (transfers_of_order order))

/-- An equivalence on the independently fixed full set of intended objects.
The identification is supplied before using either arithmetic assertion. -/
theorem full_iff_reciprocal {I : Type*} {genuine : I → ℂ → Prop}
    {rows : ℕ → Test} (U : UniversalCompletedLFamily)
    (e : Identification I genuine U) (L : Occurrence R U)
    (P : Plan R rows) (marks : L.Readout)
    (a : ∀ i, Expansion (rows i)) (codes : ∀ i, Rounded (rows i))
    (poles : ∀ i, PoleGrowth (a i)) (regular : ∀ i, RegularGrowth (a i))
    (reverse : ReverseReadout rows U) (cx1 : CX_ARITHMETIC_CI_RUN) :
    (∀ i z, genuine i z → z.re = (1 : ℝ) / 2) ↔ CX_REC rows :=
  (full_iff e).symm.trans
    (urh_iff_reciprocal U L P marks a codes poles regular reverse cx1)

/-- Exact project statement. -/
example (U : UniversalCompletedLFamily) :
    UNIVERSAL_RH U ↔
      ∀ X : U.Object, ∀ z : ℂ, U.nontrivialZero X z → z.re = (1 : ℝ) / 2 :=
  Iff.rfl

end URHCXSpine.Reciprocal
end
