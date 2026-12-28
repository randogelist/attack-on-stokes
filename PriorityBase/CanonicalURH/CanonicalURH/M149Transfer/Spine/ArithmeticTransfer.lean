import CanonicalURH.M149Transfer.Spine.Checks176
import CanonicalURH.M149Transfer.Spine.RationalLevel
import CanonicalURH.M149Transfer.Spine.CuspidalEnergy

/-! The transfer on actual rounded inputs. Its arithmetic formulation
quantifies only over degrees, levels and finite rational certificates after
the Taylor tables have been supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer
open Filter
variable {D I Row : Type*}

namespace TaylorRows
variable (T : TaylorRows D I)

def RowPass (i : I) (y : ℤ) : Prop :=
  ∃ L, Allowed L ∧ ∃ N : ℕ, ∀ k ≥ N, Rational176.Pass (T.tables i y L) k

def RationalTransfer : Prop := ∀ i y, T.RowPass i y

def ArithmeticSplit (data : Cuspidal181.Data Row) (d4 : I → Prop) : Prop :=
  Cuspidal181.EnergyTest data ∧ ∀ i, d4 i → ∀ y, T.RowPass i y

theorem rowPass_iff (i : I) (y : ℤ) :
    T.RowPass i y ↔ (T.toTests.block i y).Transfer176 := by
  constructor
  · rintro ⟨L,hL,N,hN⟩
    exact ⟨L,hL,eventually_atTop.2 ⟨N,fun k hk =>
      (Rational176.pass_iff_score (T.tables i y L) k).mp (hN k hk)⟩⟩
  · rintro ⟨L,hL,h⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    exact ⟨L,hL,N,fun k hk => (Rational176.pass_iff_score (T.tables i y L) k).mpr (hN k hk)⟩

theorem rationalTransfer_iff : T.RationalTransfer ↔ T.toTests.Transfer176 :=
  ⟨fun h i y => (T.rowPass_iff i y).mp (h i y),
   fun h i y => (T.rowPass_iff i y).mpr (h i y)⟩

theorem arithmeticSplit_iff (data : Cuspidal181.Data Row) (d4 : I → Prop) :
    T.ArithmeticSplit data d4 ↔ T.toTests.Split181 data d4 :=
  ⟨fun h => ⟨(Cuspidal181.test_iff_energyTest data).mpr h.1,
     fun i hi y => (T.rowPass_iff i y).mp (h.2 i hi y)⟩,
   fun h => ⟨(Cuspidal181.test_iff_energyTest data).mp h.1,
     fun i hi y => (T.rowPass_iff i y).mpr (h.2 i hi y)⟩⟩

/-- Negating the full CX fixes one row and one height. Each possible
degree must fail at arbitrarily late levels at that same row and height. -/
theorem not_rationalTransfer_iff :
    ¬ T.RationalTransfer ↔ ∃ i y, ∀ L, Allowed L → ∀ N : ℕ, ∃ k ≥ N,
      Rational176.Fail (T.tables i y L) k := by
  rw [T.rationalTransfer_iff,not_transfer176_iff]
  simp only [Rational176.fail_iff_score,TaylorRows.toTests]

theorem rationalTransfer_of_equal
    (h : ∀ i y k, (T.tables i y 2).data k true = (T.tables i y 2).data k false) :
    T.RationalTransfer :=
  T.rationalTransfer_iff.mpr (cancelled176 T h)

theorem canonical_of_rational {R : Germs D}
    (red : T.toTests.RegistryReduction R) (an : T.toTests.Analysis176 R)
    (hr : CX_RH) (hm : DirichletLine) (ht : T.RationalTransfer) : R.Canonical :=
  Tests.canonical_of_176 red an hr hm (T.rationalTransfer_iff.mp ht)

theorem canonical_of_arithmeticSplit {R : Germs D}
    {data : Cuspidal181.Data Row} {d4 : I → Prop} {cusp : Row → D}
    (red : T.toTests.RegistryReduction R) (an : T.toTests.Analysis176 R)
    (sec : T.toTests.Sectors181 R data d4 cusp) (hr : CX_RH) (hm : DirichletLine)
    (ht : T.ArithmeticSplit data d4) : R.Canonical :=
  Tests.canonical_of_181 red an sec hr hm ((T.arithmeticSplit_iff data d4).mp ht)

end TaylorRows

namespace R3

/-- Arithmetic presentation of (176) on the rounded tables. -/
def CX_M149_TRANSFER (T : TaylorRows D I) : Prop := T.RationalTransfer

theorem cx_iff_r2 (T : TaylorRows D I) :
    CX_M149_TRANSFER T ↔ R2.CX_M149_TRANSFER T.toTests :=
  T.rationalTransfer_iff

end R3
end UniversalRHTransfer
end
