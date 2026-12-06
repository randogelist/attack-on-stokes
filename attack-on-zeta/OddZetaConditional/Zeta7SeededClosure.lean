import OddZetaConditional.SoftAxioms
import OddZetaConditional.Zeta7SmallCircle

/-!
# Zeta(7) single-seed witnessed soft closure

O1 and O2 are the same already-admitted PhaseData and CircleRealization
objects from SoftAxioms, specialized to k=3. O3a and O3b are explicitly
admitted here at the selected radius, on those exact objects. Their
SOFTCLOSED_NEW_ADMISSION status is assumption metadata, not proof evidence.

The selected seed coordinates (1/400, 1/500) are not axioms. The numerical
region is checked by the existing small-circle receiver's theorems.

The sole remaining input to this receiving route is the actual cofinal
prime-sum certificate O4, at the same selected phase. No axiom supplies
O4, the existence of an admissible realization, or irrationality.
The admissible realization type is nonempty iff the seed certificate holds.

This module is prepared source, not a native work pass.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnZeta.Zeta7SeededClosure

open Zeta7SmallCircle

/-- O1: reuse the exact existing soft-closed determinant/phase provider. -/
abbrev selectedPhase : PhaseData 3 := SoftAxioms.phaseData 3 (by decide)

/-- O2: reuse the circle tied to that same phase. -/
abbrev selectedCircle : CircleRealization selectedPhase :=
  SoftAxioms.circle 3 (by decide)

/-- O3a: SOFTCLOSED_NEW_ADMISSION, the fixed-radius Mellin provider.
This assumes a uniform analytic transfer from a minor-arc row bound;
it does not assert that any such cofinal row family exists. -/
axiom mellinAtSeed :
  MellinPointwiseInput selectedPhase selectedCircle radius

/-- O3b: SOFTCLOSED_NEW_ADMISSION, the NEW radius Jensen estimate.
The historical radius-1/4 estimate is not used as a proof of this axiom. -/
axiom jensenAtSeed :
  JensenInputAt selectedPhase selectedCircle radius

/-- O4: literal remaining arithmetic certificate; deliberately uninhabited
in this source. Defining this proposition does not assume it. -/
abbrev SeedAdmission : Prop :=
  AHVRPNT_ZETA7_POSITIVE_MINOR_ARC_SAVING selectedPhase

/-- The selected coordinates, not an asserted arithmetic estimate. -/
def selectedSeed : ℝ × ℝ := (saving, radius)

theorem selectedSeed_geometry :
    0 < selectedSeed.2 ∧
    selectedSeed.2 < selectedSeed.1 ∧
    selectedSeed.1 < (1 / 4 : ℝ) :=
  ⟨radius_pos, radius_lt_saving, saving_lt_quarter⟩

/-- This specialization accepts precisely the selected coordinates and the
full arithmetic certificate. A different seed requires a compatible
generalized receiver or another specialization, not a changed meaning
for the hard-coded minor-arc predicate. -/
def ValidSeed (s : ℝ × ℝ) : Prop :=
  s = selectedSeed ∧
  0 < s.2 ∧ s.2 < s.1 ∧ s.1 < (1 / 4 : ℝ) ∧ SeedAdmission

/-- Coordinates alone do not witness the existential statement. -/
def AdmissibleRealization := {s : ℝ × ℝ // ValidSeed s}

theorem selectedSeed_valid_iff :
    ValidSeed selectedSeed ↔ SeedAdmission := by
  constructor
  · intro h
    exact h.2.2.2.2
  · intro A
    exact ⟨rfl, selectedSeed_geometry.1, selectedSeed_geometry.2.1,
      selectedSeed_geometry.2.2, A⟩

/-- The witness constructor is total on actual seed certificates only. -/
def realizationOfAdmission (A : SeedAdmission) : AdmissibleRealization :=
  ⟨selectedSeed, selectedSeed_valid_iff.mpr A⟩

theorem admissionOfRealization (W : AdmissibleRealization) :
    SeedAdmission :=
  W.property.2.2.2.2

/-- Exact logical gate for the selected seed. This theorem does not prove
either side of the equivalence in isolation. -/
theorem ZETA7_ADMISSIBLE_REALIZATION_NONEMPTY_IFF :
    Nonempty AdmissibleRealization ↔ SeedAdmission := by
  constructor
  · rintro ⟨W⟩
    exact admissionOfRealization W
  · intro A
    exact ⟨realizationOfAdmission A⟩

/-- The small-circle packet is constructed, not separately assumed. -/
theorem ZETA7_SELECTED_SEED_TO_O4 (A : SeedAdmission) :
    Nonempty (SmallScalarHVRPacket selectedCircle radius) :=
  ZETA7_MINOR_ARC_TO_O4 selectedCircle mellinAtSeed A

/-- Single-input soft receiver. All four analytic/phase providers have
been instantiated with the designated visible soft assumptions. -/
theorem ZETA7_IRRATIONALITY_FROM_SEED_ADMISSION (A : SeedAdmission) :
    Irrational (oddZeta 3) :=
  AHVRPNT_ZETA7_IRRATIONALITY_FROM_MINOR_ARC_SAVING
    selectedPhase selectedCircle mellinAtSeed jensenAtSeed A

/-- Witnessed closure receiver. Nonemptiness is an explicit hypothesis,
not an axiom or a theorem already supplied by this module. -/
theorem ZETA7_SINGLE_SEED_WITNESSED_CLOSURE
    (W : Nonempty AdmissibleRealization) : Irrational (oddZeta 3) :=
  ZETA7_IRRATIONALITY_FROM_SEED_ADMISSION
    (ZETA7_ADMISSIBLE_REALIZATION_NONEMPTY_IFF.mp W)

end AttackOnZeta.Zeta7SeededClosure
