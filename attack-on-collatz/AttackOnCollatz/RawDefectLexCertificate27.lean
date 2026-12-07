import AttackOnCollatz.DefectLexCertificate27

/-!
# Raw numeric defect-valuation certificates

External search programs should emit plain natural-number data rather than
proof-carrying `Fin` values.  This module defines a total decoder:

* `stateCountCode = q` decodes to `q + 1` states;
* state indices are reduced modulo the decoded state count;
* missing rank/defect table entries decode to zero;
* a Boolean tag selects phase or depth edges.

The raw checker is exactly the checker of the decoded proof-facing
certificate.  Dynamic first-return coverage remains an explicit theorem
premise; no generated data is trusted merely because it decodes.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Total natural lookup with zero default. -/
def rawNatAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => rawNatAt xs i

structure RawDefectLexReturnEdge27 where
  target : ℕ
  source : ℕ
  isDepth : Bool
  exponent : ℕ
  oddMultiplier : ℕ

structure RawDefectLexReturnCertificate27 where
  stateCountCode : ℕ
  phaseRank : List ℕ
  defectSlope : List ℕ
  defectOffset : List ℕ
  edges : List RawDefectLexReturnEdge27

namespace RawDefectLexReturnCertificate27

/-- Decoded positive state count. -/
def stateCount (R : RawDefectLexReturnCertificate27) : ℕ :=
  R.stateCountCode + 1

/-- Decode one raw state index by canonical modular reduction. -/
def decodeState (R : RawDefectLexReturnCertificate27)
    (i : ℕ) : Fin R.stateCount :=
  ⟨i % R.stateCount, Nat.mod_lt i (by
    unfold stateCount
    omega)⟩

/-- Decode one raw edge. -/
def decodeEdge (R : RawDefectLexReturnCertificate27)
    (e : RawDefectLexReturnEdge27) :
    DefectLexReturnEdge27 R.stateCount where
  target := R.decodeState e.target
  source := R.decodeState e.source
  kind := if e.isDepth then
      FrontierSuper.LexReturnEdgeKind27.depth
    else FrontierSuper.LexReturnEdgeKind27.phase
  exponent := e.exponent
  oddMultiplier := e.oddMultiplier

/-- Decode raw numeric data into the proof-facing finite certificate. -/
def decode (R : RawDefectLexReturnCertificate27) :
    DefectLexReturnCertificate27 where
  stateCount := R.stateCount
  stateCount_pos := by
    unfold stateCount
    omega
  phaseRank := fun i => rawNatAt R.phaseRank i.1
  defectSlope := fun i => rawNatAt R.defectSlope i.1
  defectOffset := fun i => rawNatAt R.defectOffset i.1
  edges := R.edges.map R.decodeEdge

/-- Executable check of the decoded finite data. -/
def check (R : RawDefectLexReturnCertificate27) : Bool :=
  R.decode.check

/-- Dynamic coverage obligation for decoded raw data. -/
def CoversFirstReturns (R : RawDefectLexReturnCertificate27) : Prop :=
  R.decode.CoversFirstReturns

/-- Validity of a raw candidate. -/
def Valid (R : RawDefectLexReturnCertificate27) : Prop :=
  R.check = true ∧ R.CoversFirstReturns

end RawDefectLexReturnCertificate27

/-- A valid raw certificate is a valid proof-facing certificate after decoding. -/
theorem decodedDefectLexCertificate_valid
    (R : RawDefectLexReturnCertificate27) (hvalid : R.Valid) :
    R.decode.Valid :=
  hvalid

/-- Raw numeric defect certificate plus bad-orbit capture implies the root
Collatz conjecture. -/
theorem RAW_DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (R : RawDefectLexReturnCertificate27) (hvalid : R.Valid) :
    CollatzConjecture :=
  DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    hCapture R.decode (decodedDefectLexCertificate_valid R hvalid)

/-- The two explicit capture clauses plus one valid raw numeric certificate
imply the root Collatz conjecture. -/
theorem MONKS_AND_RAW_DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (R : RawDefectLexReturnCertificate27) (hvalid : R.Valid) :
    CollatzConjecture :=
  MONKS_AND_DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    hdiv hcycle R.decode (decodedDefectLexCertificate_valid R hvalid)

end AttackOnCollatz
