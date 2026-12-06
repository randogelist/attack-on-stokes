import AttackOnTPC.ConjecturalClosureCore
import LanglandsAssembly.GrandRHEquivalences

set_option autoImplicit false
noncomputable section

open LanglandsAssembly
open AttackOnTPC.TraceReceiver
open AttackOnTPC.UnifiedTrace

namespace AttackOnTPC.ConjecturalClosure

/-!
A single quantitative certificate couples the exact twin trace to the
actual marked zero divisor of a selected Langlands family. The none probe
retains the arithmetic certificate; a fixed off-line zero incurs a penalty
which no choice of the arithmetic cutoff can absorb at every level.

The resulting equivalence is TPC AND GrandRH for an exact readout. A supplied
project GrandRH endpoint makes this a further TPC-equivalent closure node.
No research axiom is declared here, and TPC alone is not asserted to imply RH.
-/

abbrev ProjectZeroProbe (F : LanglandsFamily) :=
  Option {p : F.Datum × ℂ // F.nontrivialZero p.1 p.2}

def projectZeroDefect (F : LanglandsFamily) : ProjectZeroProbe F → ℝ
  | none => 0
  | some z => |z.val.2.re - (1 : ℝ) / 2|

def jointProjectMargin (A : ℕ → ℝ) (F : LanglandsFamily)
    (R X : ℕ) (z : ProjectZeroProbe F) : ℝ :=
  unifiedMargin A R X -
    ((R : ℝ) + 1) * (1 + |finiteTrace A X|) * projectZeroDefect F z

def JointProjectCertificate (A : ℕ → ℝ) (F : LanglandsFamily) : Prop :=
  ∀ R : ℕ, ∃ X : ℕ, ∀ z : ProjectZeroProbe F,
    0 ≤ jointProjectMargin A F R X z

theorem projectZeroDefect_nonneg (F : LanglandsFamily)
    (z : ProjectZeroProbe F) : 0 ≤ projectZeroDefect F z := by
  cases z with
  | none => exact le_rfl
  | some z => exact abs_nonneg _

theorem projectZeroDefect_eq_zero_of_grand (F : LanglandsFamily)
    (hGrand : GRAND_RH_PLUS F) (z : ProjectZeroProbe F) :
    projectZeroDefect F z = 0 := by
  cases z with
  | none => rfl
  | some z =>
      change |z.val.2.re - (1 : ℝ) / 2| = 0
      rw [hGrand z.val.1 z.val.2 z.property, sub_self, abs_zero]

theorem unified_of_joint (A : ℕ → ℝ) (F : LanglandsFamily)
    (h : JointProjectCertificate A F) : UnifiedTraceCertificate A := by
  intro R
  obtain ⟨X, hX⟩ := h R
  refine ⟨X, ?_⟩
  simpa only [jointProjectMargin, projectZeroDefect, mul_zero, sub_zero]
    using hX none

theorem grand_of_joint (A : ℕ → ℝ) (F : LanglandsFamily)
    (h : JointProjectCertificate A F) : GRAND_RH_PLUS F := by
  intro D ρ hρ
  by_contra hline
  let d : ℝ := |ρ.re - (1 : ℝ) / 2|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hline)
  obtain ⟨R, hR⟩ := exists_nat_gt (1 / d)
  obtain ⟨X, hX⟩ := h R
  have hRd : (1 : ℝ) < (R : ℝ) * d := (div_lt_iff₀ hd).mp hR
  have hRpd : (1 : ℝ) < ((R : ℝ) + 1) * d := by nlinarith
  have hRnonneg : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  have hFactor : 0 < 1 + |finiteTrace A X| := by positivity
  have hLarge : 1 + |finiteTrace A X| <
      ((R : ℝ) + 1) * (1 + |finiteTrace A X|) * d := by
    calc
      _ = 1 * (1 + |finiteTrace A X|) := by ring
      _ < (((R : ℝ) + 1) * d) * (1 + |finiteTrace A X|) :=
        mul_lt_mul_of_pos_right hRpd hFactor
      _ = _ := by ring
  have hPrefixPenalty : 0 ≤ ((R : ℝ) + 1) *
      (1 + |finiteTrace A X|) * prefixDefect A R :=
    mul_nonneg (mul_nonneg (by positivity) hFactor.le)
      (prefixDefect_nonneg A R)
  have hProbe := hX (some ⟨(D, ρ), hρ⟩)
  change 0 ≤ unifiedMargin A R X -
    ((R : ℝ) + 1) * (1 + |finiteTrace A X|) * d at hProbe
  unfold unifiedMargin at hProbe
  linarith [le_abs_self (finiteTrace A X)]

theorem joint_of_unified_and_grand (A : ℕ → ℝ) (F : LanglandsFamily)
    (hUnified : UnifiedTraceCertificate A) (hGrand : GRAND_RH_PLUS F) :
    JointProjectCertificate A F := by
  intro R
  obtain ⟨X, hX⟩ := hUnified R
  refine ⟨X, ?_⟩
  intro z
  simpa only [jointProjectMargin,
    projectZeroDefect_eq_zero_of_grand F hGrand z, mul_zero, sub_zero] using hX

theorem JOINT_CERTIFICATE_IFF_UNIFIED_AND_GRAND
    (A : ℕ → ℝ) (F : LanglandsFamily) :
    JointProjectCertificate A F ↔
      UnifiedTraceCertificate A ∧ GRAND_RH_PLUS F :=
  ⟨fun h => ⟨unified_of_joint A F h, grand_of_joint A F h⟩,
    fun h => joint_of_unified_and_grand A F h.1 h.2⟩

theorem JOINT_CERTIFICATE_IFF_TPC_AND_GRAND
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (F : LanglandsFamily) :
    JointProjectCertificate A F ↔ TwinPrimeConjecture ∧ GRAND_RH_PLUS F :=
  (JOINT_CERTIFICATE_IFF_UNIFIED_AND_GRAND A F).trans
    (and_congr ((TRACE_IFF_UNIFIED A hA).symm.trans
      (TPC_IFF_TRACE A hA).symm) Iff.rfl)

theorem TPC_IFF_JOINT_CERTIFICATE
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (F : LanglandsFamily)
    (hGrand : GRAND_RH_PLUS F) :
    TwinPrimeConjecture ↔ JointProjectCertificate A F := by
  constructor
  · intro hTPC
    exact (JOINT_CERTIFICATE_IFF_TPC_AND_GRAND A hA F).mpr ⟨hTPC, hGrand⟩
  · intro hJoint
    exact ((JOINT_CERTIFICATE_IFF_TPC_AND_GRAND A hA F).mp hJoint).1

theorem TPC_IFF_CANONICAL_JOINT_CERTIFICATE
    (F : LanglandsFamily) (hGrand : GRAND_RH_PLUS F) :
    TwinPrimeConjecture ↔ JointProjectCertificate canonicalReadout F :=
  TPC_IFF_JOINT_CERTIFICATE canonicalReadout canonicalReadout_exact F hGrand

theorem JOINT_CERTIFICATE_IFF_TPC_AND_ALL_SLOPE_QQRH
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (F : LanglandsFamily)
    (I : ATierGrandRHStructural.IdentityPackage) :
    JointProjectCertificate A F ↔ TwinPrimeConjecture ∧ FamilyAllSlopeQQRH F :=
  (JOINT_CERTIFICATE_IFF_TPC_AND_GRAND A hA F).trans
    (and_congr Iff.rfl (GRAND_RH_PLUS_iff_familyAllSlopeQQRH I F))

theorem JOINT_CERTIFICATE_IFF_TPC_AND_COFINAL_QQRH
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (F : LanglandsFamily)
    (I : ATierGrandRHStructural.IdentityPackage) :
    JointProjectCertificate A F ↔
      TwinPrimeConjecture ∧ FamilyCofinalSlopeQQRH F :=
  (JOINT_CERTIFICATE_IFF_TPC_AND_GRAND A hA F).trans
    (and_congr Iff.rfl (GRAND_RH_PLUS_iff_familyCofinalSlopeQQRH I F))

theorem JOINT_CERTIFICATE_IFF_TPC_AND_CAYLEY_ZERO_LOSS
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (F : LanglandsFamily)
    (I : ATierGrandRHStructural.IdentityPackage) :
    JointProjectCertificate A F ↔
      TwinPrimeConjecture ∧ FamilyCayleyZeroLoss I F :=
  (JOINT_CERTIFICATE_IFF_TPC_AND_GRAND A hA F).trans
    (and_congr Iff.rfl (GRAND_RH_PLUS_iff_familyCayleyZeroLoss I F))

theorem JOINT_CERTIFICATE_IFF_TPC_AND_CAYLEY_SATURATION
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (F : LanglandsFamily)
    (I : ATierGrandRHStructural.IdentityPackage) :
    JointProjectCertificate A F ↔
      TwinPrimeConjecture ∧ FamilyCayleySaturation I F :=
  (JOINT_CERTIFICATE_IFF_TPC_AND_GRAND A hA F).trans
    (and_congr Iff.rfl (GRAND_RH_PLUS_iff_familyCayleySaturation I F))

theorem JOINT_CERTIFICATE_IFF_TPC_AND_CAYLEY_UNIT_ENERGY
    (A : ℕ → ℝ) (hA : ExactRatioReadout A) (F : LanglandsFamily)
    (I : ATierGrandRHStructural.IdentityPackage) :
    JointProjectCertificate A F ↔
      TwinPrimeConjecture ∧ FamilyCayleyUnitEnergyPreservation I F :=
  (JOINT_CERTIFICATE_IFF_TPC_AND_GRAND A hA F).trans
    (and_congr Iff.rfl (GRAND_RH_PLUS_iff_familyCayleyUnitEnergyPreservation I F))

end AttackOnTPC.ConjecturalClosure
