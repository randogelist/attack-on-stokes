import CanonicalURH.M149Transfer.Spine.Receiver176
import CanonicalURH.M149Transfer.Spine.Cuspidal181

/-! Working form (181). The cuspidal threshold is cofinal, whereas
the geometric threshold keeps the full tail of the same degree. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer
variable {D I Row : Type*}

def Germs.Line181 (R : Germs D) (d : D) : Prop :=
  (∃ f, R.Comp d f) ∧ ∀ f z, R.Comp d f → Mark f z → z.re = 1/2

namespace Tests

def Geometric176 (A : Tests D I) (d4 : I → Prop) : Prop :=
  ∀ i, d4 i → ∀ y, (A.block i y).Transfer176

def Split181 (A : Tests D I) (data : Cuspidal181.Data Row) (d4 : I → Prop) : Prop :=
  Cuspidal181.Test data ∧ A.Geometric176 d4

/-- BX01 and BX34 identify the retained non-D4 descriptors inside the
full normalized cuspidal family. The analytic dichotomy is (172) at q = 1. -/
structure Sectors181 (A : Tests D I) (R : Germs D) (data : Cuspidal181.Data Row)
    (d4 : I → Prop) (cusp : Row → D) : Prop where
  rows : ∀ i, d4 i ∨ ∃ r, cusp r = A.pick i
  dichotomy : CX_RH → DirichletLine →
    Cuspidal181.Dichotomy data (fun r => R.Line181 (cusp r))

variable {A : Tests D I} {R : Germs D} {data : Cuspidal181.Data Row}
  {d4 : I → Prop} {cusp : Row → D}

/-- Only the D4 rows use the reconstruction theorem in this direction. -/
theorem covered_of_181 (an : A.Analysis176 R) (sec : A.Sectors181 R data d4 cusp)
    (hr : CX_RH) (hm : DirichletLine) (h : A.Split181 data d4) : A.Covered22 R := by
  have hc := (Cuspidal181.test_iff_of_dichotomy (sec.dichotomy hr hm)).mp h.1
  apply covered_of_rows176
  intro i
  rcases sec.rows i with hi | ⟨r,he⟩
  · exact rowCovered_of_176 an i (h.2 i hi)
  · have hl : R.Line181 (A.pick i) := he ▸ hc r
    exact ⟨hl.1, fun f z hf hz ho => (ho (hl.2 f z hf hz)).elim⟩

theorem canonical_of_181 (red : A.RegistryReduction R) (an : A.Analysis176 R)
    (sec : A.Sectors181 R data d4 cusp) (hr : CX_RH) (hm : DirichletLine)
    (h : A.Split181 data d4) : R.Canonical :=
  Germs.of_projected hr hm (project red (covered_of_181 an sec hr hm h))

theorem transfer176_iff_181 (red : A.RegistryReduction R) (an : A.Analysis176 R)
    (recov : A.ClearingRecovery176 R) (sec : A.Sectors181 R data d4 cusp)
    (hr : CX_RH) (hm : DirichletLine) : A.Transfer176 ↔ A.Split181 data d4 := by
  constructor
  · intro ht
    have hc := canonical_of_176 red an hr hm ht
    refine ⟨(Cuspidal181.test_iff_of_dichotomy (sec.dichotomy hr hm)).mpr ?_,
      fun i _ => ht i⟩
    exact fun r => ⟨hc.1 (cusp r), hc.2 (cusp r)⟩
  · exact fun h => transfer176_of_cover recov (covered_of_181 an sec hr hm h)

end Tests
end UniversalRHTransfer
end
