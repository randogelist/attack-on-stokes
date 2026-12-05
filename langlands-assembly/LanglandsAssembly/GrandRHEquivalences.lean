import LanglandsAssembly.ATierGrandRHStructural
import LanglandsAssembly.LanglandsCompletion

set_option autoImplicit false
noncomputable section

namespace LanglandsAssembly

open ATierGrandRHStructural

/-- No nontrivial zero of the family lies inside the slope-`m` wedge. -/
def FamilyQQRH (F : LanglandsFamily) (m : ℝ) : Prop :=
  ∀ D : F.Datum, ∀ ρ : ℂ,
    F.nontrivialZero D ρ →
      ¬ (|ρ.im| < m * |ρ.re - (1 : ℝ) / 2|)

/-- The family QQRH criterion at every positive slope. -/
def FamilyAllSlopeQQRH (F : LanglandsFamily) : Prop :=
  ∀ m : ℝ, 0 < m → FamilyQQRH F m

/-- The family QQRH criterion on a cofinal set of positive slopes. -/
def FamilyCofinalSlopeQQRH (F : LanglandsFamily) : Prop :=
  ∀ M : ℝ, 0 < M →
    ∃ m : ℝ, M ≤ m ∧ FamilyQQRH F m

/-- Every nontrivial family zero has zero Cayley defect. -/
def FamilyCayleyZeroLoss
    (A : IdentityPackage) (F : LanglandsFamily) : Prop :=
  ∀ D : F.Datum, ∀ ρ : ℂ,
    F.nontrivialZero D ρ → A.cayleyDefect ρ.re = 0

/-- Every nontrivial family zero saturates the Cayley contraction. -/
def FamilyCayleySaturation
    (A : IdentityPackage) (F : LanglandsFamily) : Prop :=
  ∀ D : F.Datum, ∀ ρ : ℂ,
    F.nontrivialZero D ρ → A.cayleyContraction ρ.re = 1

/-- Every nontrivial family zero preserves the canonical unit-state energy. -/
def FamilyCayleyUnitEnergyPreservation
    (A : IdentityPackage) (F : LanglandsFamily) : Prop :=
  ∀ D : F.Datum, ∀ ρ : ℂ,
    F.nontrivialZero D ρ →
      A.scalarEnergy (A.cayleyStep ρ.re 1) = A.scalarEnergy 1

/-- GrandRH-plus is equivalent to the all-slope family QQRH criterion. -/
theorem GRAND_RH_PLUS_iff_familyAllSlopeQQRH
    (A : IdentityPackage) (F : LanglandsFamily) :
    GRAND_RH_PLUS F ↔ FamilyAllSlopeQQRH F := by
  constructor
  · intro hGRH m hm D ρ hρ hWedge
    have hline : ρ.re = (1 : ℝ) / 2 := hGRH D ρ hρ
    have hneg : |ρ.im| < 0 := by
      simpa [hline] using hWedge
    exact (not_lt_of_ge (abs_nonneg ρ.im)) hneg
  · intro hAll D ρ hρ
    by_contra hline
    rcases A.offLineCapturedBySlope ρ hline with ⟨m, hm, hWedge⟩
    exact (hAll m hm D ρ hρ) hWedge

/-- GrandRH-plus is equivalent to the cofinal-slope family QQRH criterion. -/
theorem GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH
    (A : IdentityPackage) (F : LanglandsFamily) :
    GRAND_RH_PLUS F ↔ FamilyCofinalSlopeQQRH F := by
  constructor
  · intro hGRH M hM
    refine ⟨M, le_rfl, ?_⟩
    exact (GRAND_RH_PLUS_iff_familyAllSlopeQQRH A F).mp hGRH M hM
  · intro hCofinal D ρ hρ
    by_contra hline
    rcases A.offLineCapturedBySlope ρ hline with ⟨M, hM, hWedge⟩
    rcases hCofinal M hM with ⟨m, hm, hQQRH⟩
    have hscale :
        M * |ρ.re - (1 : ℝ) / 2| ≤
          m * |ρ.re - (1 : ℝ) / 2| :=
      mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    exact (hQQRH D ρ hρ) (lt_of_lt_of_le hWedge hscale)

/-- GrandRH-plus is equivalent to family-wide Cayley zero loss. -/
theorem GRAND_RH_PLUS_iff_familyCayleyZeroLoss
    (A : IdentityPackage) (F : LanglandsFamily) :
    GRAND_RH_PLUS F ↔ FamilyCayleyZeroLoss A F := by
  constructor
  · intro hGRH D ρ hρ
    exact (A.cayleyDefect_eq_zero_iff ρ.re).2 (hGRH D ρ hρ)
  · intro hLoss D ρ hρ
    exact (A.cayleyDefect_eq_zero_iff ρ.re).1 (hLoss D ρ hρ)

/-- GrandRH-plus is equivalent to family-wide Cayley saturation. -/
theorem GRAND_RH_PLUS_iff_familyCayleySaturation
    (A : IdentityPackage) (F : LanglandsFamily) :
    GRAND_RH_PLUS F ↔ FamilyCayleySaturation A F := by
  constructor
  · intro hGRH D ρ hρ
    exact (A.cayleyContraction_eq_one_iff ρ.re).2 (hGRH D ρ hρ)
  · intro hSat D ρ hρ
    exact (A.cayleyContraction_eq_one_iff ρ.re).1 (hSat D ρ hρ)

/-- GrandRH-plus is equivalent to family-wide unit-energy preservation. -/
theorem GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation
    (A : IdentityPackage) (F : LanglandsFamily) :
    GRAND_RH_PLUS F ↔ FamilyCayleyUnitEnergyPreservation A F := by
  constructor
  · intro hGRH D ρ hρ
    exact (A.cayleyStep_unit_saturates_iff_center ρ.re).2
      (hGRH D ρ hρ)
  · intro hEnergy D ρ hρ
    exact (A.cayleyStep_unit_saturates_iff_center ρ.re).1
      (hEnergy D ρ hρ)

/-- The generic family-level GrandRH-plus equivalence atlas. -/
theorem GRAND_RH_PLUS_EQUIVALENCE_ATLAS
    (A : IdentityPackage) (F : LanglandsFamily) :
    (GRAND_RH_PLUS F ↔ FamilyAllSlopeQQRH F) ∧
    (GRAND_RH_PLUS F ↔ FamilyCofinalSlopeQQRH F) ∧
    (GRAND_RH_PLUS F ↔ FamilyCayleyZeroLoss A F) ∧
    (GRAND_RH_PLUS F ↔ FamilyCayleySaturation A F) ∧
    (GRAND_RH_PLUS F ↔ FamilyCayleyUnitEnergyPreservation A F) := by
  exact ⟨GRAND_RH_PLUS_iff_familyAllSlopeQQRH A F,
    GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH A F,
    GRAND_RH_PLUS_iff_familyCayleyZeroLoss A F,
    GRAND_RH_PLUS_iff_familyCayleySaturation A F,
    GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation A F⟩

/-- The atlas instantiated by the allowed external A-Tier identity package. -/
theorem A_TIER_GRAND_RH_PLUS_EQUIVALENCE_ATLAS
    (F : LanglandsFamily) :
    (GRAND_RH_PLUS F ↔ FamilyAllSlopeQQRH F) ∧
    (GRAND_RH_PLUS F ↔ FamilyCofinalSlopeQQRH F) ∧
    (GRAND_RH_PLUS F ↔
      FamilyCayleyZeroLoss ATierGrandRHStructural.identities F) ∧
    (GRAND_RH_PLUS F ↔
      FamilyCayleySaturation ATierGrandRHStructural.identities F) ∧
    (GRAND_RH_PLUS F ↔
      FamilyCayleyUnitEnergyPreservation
        ATierGrandRHStructural.identities F) :=
  GRAND_RH_PLUS_EQUIVALENCE_ATLAS
    ATierGrandRHStructural.identities F

end LanglandsAssembly
