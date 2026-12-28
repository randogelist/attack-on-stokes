import RoyalCourtWOB.Spine.BX05
import RoyalCourtWOB.Spine.BX07
import RoyalCourtWOB.Spine.BX09
import RoyalCourtWOB.Spine.TransferObjects

/-! BX10. The positive schedule and all sampled queries live over one
fixed language. The starting coordinate comes from coverage. -/
namespace RoyalCourtWOB.ProductModel

open Codes Codes.Ramified
set_option autoImplicit false
noncomputable section

universe u v w

variable {ι : Type u} [LinearOrder ι]
  {old : Family} [LinearOrder (OldIndex old)] {Q : Type v} {N : Type w}
  {R : RequestCodes old Q N} {P : DigitOrder Q N} {W : TapeWorld old P}
  {L : InitialListings (OldIndex old)} {B : TreeBook ι}

def blockedCode (B : TreeBook ι) : Z :=
  familyCode (edgeFilter (bookGraph (constantBook B)))

/-- For each isolated coordinate and formula whose leaves are already
available, require the forcing truth law on that coordinate. The input
is the same trace presentation in every instance. -/
def LocalForcing (W : TapeWorld old P) (B : TreeBook ι) (E : Atoms) : Prop :=
  ∀ (j : OldIndex old) (t : Recipe), W.AvailableAt t.inputs j →
    ∃ C : Coordinate B (fun _ => false) (W.branch j), Nonempty (QueryLaw C E t)

def Joint (R : RequestCodes old Q N) (P : DigitOrder Q N)
    (G : DigitInterpretation P) (B : TreeBook ι) : Prop :=
  Scheduled R.agenda P old (oldOrder old) G ∧
  SampleReads (fixedData R P (constantBook B)).universeClass (constantBook B)

theorem BX10_readings (R : RequestCodes old Q N) (W : TapeWorld old P) (B : TreeBook ι)
    (h : LocalForcing W B (tableData R P B).lang) :
    SampleReads (fixedData R P (constantBook B)).universeClass (constantBook B) := by
  obtain ⟨a,_⟩ := W.covers (fun _ => false)
  rw [BX07] at h
  exact sampleReads_of_fresh
    (fresh_of_world (W := W) (B := B) (E := (fixedData R P (constantBook B)).lang)
      (R.name a) h)

theorem BX10 (R : RequestCodes old Q N) (W : TapeWorld old P) (B : TreeBook ι)
    (ground : GroundData R P W.interpretation L) (fusion : ProductFusion P old)
    (truth : LocalForcing W B (tableData R P B).lang) :
    Joint R P W.interpretation B :=
  ⟨BX04 ground fusion,BX10_readings R W B truth⟩

variable {G : DigitInterpretation P}

theorem Joint.obstruct (h : Joint R P G B) :
    Obstruction (fixedData R P (constantBook B)).universeClass (blockedCode B) :=
  obstruction_of_samples (fixedData R P (constantBook B)).fragment.shared
    (internal_filter (constantBook B) R P) h.2

theorem Joint.class_result (h : Joint R P G B) :
    let D := fixedData R P (constantBook B)
    ZFLaws D.lang D.universeClass ∧ ObjectWob D.universeClass ∧ ¬ ObjectBPI D.universeClass :=
  ⟨model_laws _,BX05_positive R (constantBook B) h.1,obstruction_not_bpi h.obstruct⟩

theorem Joint.separation (h : Joint R P G B) :
    SetSeparation (fixedData R P (constantBook B)).lang (blockedCode B) :=
  shrink_witnesses (E := (fixedData R P (constantBook B)).lang)
    (BX05_positive R (constantBook B) h.1) h.obstruct

end
end RoyalCourtWOB.ProductModel
