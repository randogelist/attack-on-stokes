import CanonicalURH.M149Transfer.Spine.ArithmeticTransfer
import CanonicalURH.M149Transfer.Spine.Split181
import CanonicalURH.M149FixedLag.Spine.LagCriterion
import CanonicalURH.M149FixedLag.Spine.LagCorrelation

/-! Join the new cuspidal test directly to the r6 reconstruction of (176).
Geometric degrees and heights keep exactly the r6 quantifiers. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer.FixedLag
variable {D I Row : Type*}

structure Family (D I Row : Type*) where
  tables : TaylorRows D I
  d4 : I → Prop
  cusp : Row → D
  input : Row → ℕ → GermInput.Input

namespace Family
variable (F : Family D I Row) {R : Germs D}

def array (r : Row) : ArrayRow := GermInput.table (F.input r)

def Geometric : Prop :=
  ∀ i, F.d4 i → ∀ y, F.tables.RowPass i y

def Determinants : Prop :=
  (∀ r, DetCofinal (F.array r)) ∧ F.Geometric

def FixedLags : Prop :=
  (∀ r, LagZero (lags (F.array r))) ∧ F.Geometric

def Rows : Prop :=
  ∀ i, F.d4 i ∨ ∃ r, F.cusp r = F.tables.toTests.pick i

def LowerData (G : Germs D) : Prop :=
  ∀ r, Lower (F.array r) (G.Line181 (F.cusp r))

def Estimates (G : Germs D) : Prop :=
  ∀ r, Bounds (F.array r) (G.Line181 (F.cusp r))

def Filters : Prop := ∀ r, ∃ q, ReferenceFilter (F.array r) q

theorem lowerData (h : F.Estimates R) : F.LowerData R :=
  fun r => (h r).toLower

theorem det_iff_fixed (he : F.Estimates R) (hf : F.Filters) :
    F.Determinants ↔ F.FixedLags := by
  constructor
  · intro h
    exact ⟨fun r => ((he r).det_iff_lags (hf r)).mp (h.1 r), h.2⟩
  · intro h
    exact ⟨fun r => ((he r).det_iff_lags (hf r)).mpr (h.1 r), h.2⟩

theorem covered (an : F.tables.toTests.Analysis176 R) (rows : F.Rows)
    (line : ∀ r, R.Line181 (F.cusp r)) (h4 : F.Geometric) :
    F.tables.toTests.Covered22 R := by
  apply Tests.covered_of_rows176
  intro i
  rcases rows i with hi | ⟨r, hr⟩
  · exact Tests.rowCovered_of_176 an i
      (fun y => (F.tables.rowPass_iff i y).mp (h4 i hi y))
  · have hl : R.Line181 (F.tables.toTests.pick i) := hr ▸ line r
    exact ⟨hl.1, fun f z hcomp hm ho => (ho (hl.2 f z hcomp hm)).elim⟩

theorem canonical_det (red : F.tables.toTests.RegistryReduction R)
    (an : F.tables.toTests.Analysis176 R) (rows : F.Rows) (lo : F.LowerData R)
    (hr : CX_RH) (hm : DirichletLine) (ht : F.Determinants) : R.Canonical :=
  Germs.of_projected hr hm (Tests.project red (F.covered an rows
    (fun r => (lo r).of_cofinal (ht.1 r)) ht.2))

theorem canonical_fixed (red : F.tables.toTests.RegistryReduction R)
    (an : F.tables.toTests.Analysis176 R) (rows : F.Rows) (lo : F.LowerData R)
    (hf : F.Filters) (hr : CX_RH) (hm : DirichletLine) (ht : F.FixedLags) : R.Canonical :=
  Germs.of_projected hr hm (Tests.project red (F.covered an rows
    (fun r => (lo r).of_fixed (hf r) (ht.1 r)) ht.2))

/-- The extra recovery and upper estimate are confined to the comparison. -/
theorem det_iff_r3 (red : F.tables.toTests.RegistryReduction R)
    (an : F.tables.toTests.Analysis176 R)
    (recov : F.tables.toTests.ClearingRecovery176 R)
    (rows : F.Rows) (he : F.Estimates R) (hr : CX_RH) (hm : DirichletLine) :
    F.Determinants ↔ R3.CX_M149_TRANSFER F.tables := by
  constructor
  · intro ht
    have hc := F.canonical_det red an rows (F.lowerData he) hr hm ht
    exact F.tables.rationalTransfer_iff.mpr (Tests.transfer176_of_canonical recov hc)
  · intro ht
    have hc := F.tables.canonical_of_rational red an hr hm ht
    refine ⟨fun r => (he r).cofinal_iff.mpr ?_, fun i _ y => ht i y⟩
    exact ⟨hc.1 (F.cusp r), hc.2 (F.cusp r)⟩

theorem fixed_iff_r3 (red : F.tables.toTests.RegistryReduction R)
    (an : F.tables.toTests.Analysis176 R)
    (recov : F.tables.toTests.ClearingRecovery176 R)
    (rows : F.Rows) (he : F.Estimates R) (hf : F.Filters)
    (hr : CX_RH) (hm : DirichletLine) :
    F.FixedLags ↔ R3.CX_M149_TRANSFER F.tables :=
  (F.det_iff_fixed he hf).symm.trans (F.det_iff_r3 red an recov rows he hr hm)

end Family
end UniversalRHTransfer.FixedLag
end
