import URHStrong.Spine.Analytics

/-!
URH is the only conclusion. Work order S01, S03, S02.
This module separates the three implications and their inputs.
-/

set_option autoImplicit false
noncomputable section

namespace URHStrong
open LanglandsAssembly TheEndOfRH

abbrev Stage01 : Prop := PartA
abbrev Stage02 (R : Set Row) (U : UniversalCompletedLFamily) : Prop :=
  PartA → PartB R U
abbrev Stage03 (R : Set Row) (U : UniversalCompletedLFamily) : Prop :=
  PartB R U → UNIVERSAL_RH U

theorem conditional_urh (R : Set Row) (U : UniversalCompletedLFamily)
    (hA : PartA)
    (hAB : PartA → PartB R U)
    (hBU : PartB R U → UNIVERSAL_RH U) :
    UNIVERSAL_RH U :=
  hBU (hAB hA)

theorem ordered (R : Set Row) (U : UniversalCompletedLFamily)
    (s01 : Stage01) (s03 : Stage03 R U) (s02 : Stage02 R U) :
    UNIVERSAL_RH U :=
  conditional_urh R U s01 s02 s03

/-- S03 reduces to one universal analytical implication. -/
def RowExclusion : Prop :=
  ∀ r : Row, Regular r → ExactBlocks r → ∀ w ∈ rightDomain, r.G w ≠ 0

theorem stage03_of_exclusion (R : Set Row) (U : UniversalCompletedLFamily)
    (exclude : RowExclusion) : Stage03 R U := by
  intro hB X z mark
  by_contra off
  obtain ⟨L, members, liftMark⟩ := hB.1 X
  obtain ⟨p, hp, zero⟩ := liftMark z mark
  obtain ⟨reg, blocks⟩ := hB.2 p.1 (members p hp)
  exact exclude p.1 reg blocks _ (right_of_off z p.2 off) zero

/-- This comparison is independent of family coverage. -/
def DigitTransfer : Prop :=
  ∀ r : Row, Accurate r → SmallPass r → ExactBlocks r

/-- The gap for the original rows remains explicit. -/
theorem stage02_of_inputs {R : Set Row} {U : UniversalCompletedLFamily}
    (realize : Realization R U) (small : SmallCertificates R)
    (transfer : DigitTransfer) : Stage02 R U := by
  intro hA
  refine ⟨realize.1, ?_⟩
  intro r hr
  obtain ⟨reg, digits⟩ := realize.2 r hr
  exact ⟨reg, transfer r digits (pass_from_late hA r (small r hr))⟩

theorem urh_of_inputs {R : Set Row} {U : UniversalCompletedLFamily}
    (hA : PartA) (exclude : RowExclusion) (realize : Realization R U)
    (small : SmallCertificates R) (transfer : DigitTransfer) : UNIVERSAL_RH U :=
  ordered R U hA (stage03_of_exclusion R U exclude)
    (stage02_of_inputs realize small transfer)

end URHStrong
end

#print axioms URHStrong.conditional_urh
#print axioms URHStrong.ordered
#print axioms URHStrong.stage03_of_exclusion
#print axioms URHStrong.stage02_of_inputs
#print axioms URHStrong.urh_of_inputs
