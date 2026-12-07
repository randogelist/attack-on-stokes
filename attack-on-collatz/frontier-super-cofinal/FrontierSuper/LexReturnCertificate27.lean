import FrontierSuper.LexReturnMeasure27

/-!
# Finite lexicographic certificates for first returns to `20 mod 27`

A finite edge is tagged as either:

* `phase`: the coarse finite-state rank decreases;
* `depth`: the coarse phase is unchanged and a supplied depth measure
  decreases.

The Boolean checker verifies all finite-state phase conditions. The coverage
obligation identifies every actual first return with a listed edge and proves
the depth decrease only for depth-tagged edges. This interface is intended for
phase plus valuation certificates.
-/

set_option autoImplicit false
noncomputable section

namespace FrontierSuper

inductive LexReturnEdgeKind27 where
  | phase
  | depth

/-- One directed finite-state edge, stored as `(target, source)`. -/
structure LexReturnEdge27 (stateCount : ℕ) where
  target : Fin stateCount
  source : Fin stateCount
  kind : LexReturnEdgeKind27

/-- Finite data for a phase-then-depth lexicographic certificate. -/
structure FiniteLexReturnCertificate27 where
  stateCount : ℕ
  stateCount_pos : 0 < stateCount
  phaseRank : Fin stateCount → ℕ
  edges : List (LexReturnEdge27 stateCount)

namespace FiniteLexReturnCertificate27

/-- The finite phase state is the residue modulo `stateCount`. -/
def stateOf (C : FiniteLexReturnCertificate27) (n : ℕ) : Fin C.stateCount :=
  ⟨n % C.stateCount, Nat.mod_lt n C.stateCount_pos⟩

/-- Check the finite phase condition associated to one edge. -/
def checkEdge (C : FiniteLexReturnCertificate27)
    (e : LexReturnEdge27 C.stateCount) : Bool :=
  match e.kind with
  | .phase => decide (C.phaseRank e.target < C.phaseRank e.source)
  | .depth => decide (C.phaseRank e.target = C.phaseRank e.source)

/-- Check all finite edges. -/
def checkEdges (C : FiniteLexReturnCertificate27) :
    List (LexReturnEdge27 C.stateCount) → Bool
  | [] => true
  | e :: es => C.checkEdge e && C.checkEdges es

/-- Executable finite-state part of the certificate. -/
def check (C : FiniteLexReturnCertificate27) : Bool :=
  C.checkEdges C.edges

/-- Dynamic obligation associated to a listed edge. Phase edges require no
additional numeric inequality; depth edges require strict depth decrease. -/
def EdgeCompatible (C : FiniteLexReturnCertificate27)
    (depth : ℕ → ℕ) (e : LexReturnEdge27 C.stateCount)
    (m n : ℕ) : Prop :=
  C.stateOf m = e.target ∧
  C.stateOf n = e.source ∧
  match e.kind with
  | .phase => True
  | .depth => depth m < depth n

/-- Every actual first return must be represented by one listed edge. -/
def CoversFirstReturns (C : FiniteLexReturnCertificate27)
    (depth : ℕ → ℕ) : Prop :=
  ∀ ⦃m n : ℕ⦄, FirstReturn27 m n →
    ∃ e ∈ C.edges, C.EdgeCompatible depth e m n

/-- Validity combines the Boolean phase check and the depth-aware coverage
proof. -/
def Valid (C : FiniteLexReturnCertificate27)
    (depth : ℕ → ℕ) : Prop :=
  C.check = true ∧ C.CoversFirstReturns depth

end FiniteLexReturnCertificate27

/-- Soundness of the recursive finite edge checker. -/
theorem lexCheckEdges_sound (C : FiniteLexReturnCertificate27) :
    ∀ edges : List (LexReturnEdge27 C.stateCount),
      C.checkEdges edges = true →
      ∀ e ∈ edges, C.checkEdge e = true := by
  intro edges
  induction edges with
  | nil =>
      intro _ e he
      simp at he
  | cons head tail ih =>
      intro hcheck e he
      simp only [FiniteLexReturnCertificate27.checkEdges,
        Bool.and_eq_true] at hcheck
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact hcheck.1
      · exact ih hcheck.2 e he

/-- A valid finite phase/depth certificate induces the lexicographic return
measure required by the closure theorem. -/
theorem natLexReturnMeasure27_of_finiteCertificate
    (C : FiniteLexReturnCertificate27) (depth : ℕ → ℕ)
    (hvalid : C.Valid depth) :
    NatLexReturnMeasure27
      (fun n => C.phaseRank (C.stateOf n)) depth := by
  intro m n hret
  obtain ⟨e, he, hcomp⟩ := hvalid.2 hret
  unfold FiniteLexReturnCertificate27.EdgeCompatible at hcomp
  rcases hcomp with ⟨hm, hn, hdynamic⟩
  have hedge : C.checkEdge e = true :=
    lexCheckEdges_sound C C.edges hvalid.1 e he
  unfold FiniteLexReturnCertificate27.checkEdge at hedge
  cases hkind : e.kind with
  | phase =>
      simp only [hkind] at hedge hdynamic
      apply Prod.lex_def.mpr
      left
      have hphase := of_decide_eq_true hedge
      simpa [hm, hn] using hphase
  | depth =>
      simp only [hkind] at hedge hdynamic
      apply Prod.lex_def.mpr
      right
      constructor
      · have hphase := of_decide_eq_true hedge
        simpa [hm, hn] using hphase
      · exact hdynamic

/-- Finite lexicographic certificate plus bad-orbit capture implies shortcut
Collatz. -/
theorem FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (C : FiniteLexReturnCertificate27) (depth : ℕ → ℕ)
    (hvalid : C.Valid depth) : ShortcutCollatz :=
  BAD_CAPTURE_AND_NAT_LEX_MEASURE_27_IMPLIES_SHORTCUT_COLLATZ
    hCapture (fun n => C.phaseRank (C.stateOf n)) depth
    (natLexReturnMeasure27_of_finiteCertificate C depth hvalid)

/-- Finite lexicographic certificate plus bad-orbit capture implies ordinary
Collatz. -/
theorem FINITE_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (C : FiniteLexReturnCertificate27) (depth : ℕ → ℕ)
    (hvalid : C.Valid depth) : Collatz :=
  BAD_CAPTURE_AND_NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
    hCapture (fun n => C.phaseRank (C.stateOf n)) depth
    (natLexReturnMeasure27_of_finiteCertificate C depth hvalid)

end FrontierSuper
