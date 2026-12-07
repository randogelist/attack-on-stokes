import FrontierSuper.FirstReturn27

/-!
# Finite ranking certificates for first returns to `20 mod 27`

This module separates the remaining constructive work into two parts:

1. a finite edge list whose rank inequalities are checked by reduction;
2. an explicit coverage theorem saying that every genuine first return induces
   one of the listed state edges.

The Boolean edge checker is fully discharged here. The coverage theorem and
the published bad-orbit capture theorem remain visible inputs.
-/

set_option autoImplicit false

namespace FrontierSuper

/-- Check every directed edge against a natural-valued state rank. An edge
`(target, source)` is accepted exactly when the target rank is smaller. -/
def checkRankEdges {k : ℕ} (rank : Fin k → ℕ) :
    List (Fin k × Fin k) → Bool
  | [] => true
  | edge :: edges =>
      decide (rank edge.1 < rank edge.2) && checkRankEdges rank edges

/-- Soundness of the finite Boolean edge check. -/
theorem checkRankEdges_sound {k : ℕ} (rank : Fin k → ℕ) :
    ∀ edges : List (Fin k × Fin k),
      checkRankEdges rank edges = true →
      ∀ edge ∈ edges, rank edge.1 < rank edge.2 := by
  intro edges
  induction edges with
  | nil =>
      intro _ edge hedge
      simp at hedge
  | cons head tail ih =>
      intro hcheck edge hedge
      simp only [checkRankEdges, Bool.and_eq_true] at hcheck
      simp only [List.mem_cons] at hedge
      rcases hedge with rfl | hedge
      · exact of_decide_eq_true hcheck.1
      · exact ih hcheck.2 edge hedge

/-- Finite-state data used to rank the actual first-return system. -/
structure FiniteReturnCertificate27 where
  stateCount : ℕ
  stateCount_pos : 0 < stateCount
  stateOf : ℕ → Fin stateCount
  stateRank : Fin stateCount → ℕ
  edges : List (Fin stateCount × Fin stateCount)

namespace FiniteReturnCertificate27

/-- Executable part of the certificate. -/
def check (C : FiniteReturnCertificate27) : Bool :=
  checkRankEdges C.stateRank C.edges

/-- Every genuine first return must be represented by a listed state edge. -/
def CoversFirstReturns (C : FiniteReturnCertificate27) : Prop :=
  ∀ ⦃m n : ℕ⦄, FirstReturn27 m n →
    (C.stateOf m, C.stateOf n) ∈ C.edges

/-- A valid finite certificate combines the decidable edge-rank check with the
mathematical transition-coverage obligation. -/
def Valid (C : FiniteReturnCertificate27) : Prop :=
  C.check = true ∧ C.CoversFirstReturns

end FiniteReturnCertificate27

/-- A valid finite certificate induces the required ranking of all natural
inputs through their finite states. -/
theorem returnRanking27_of_finiteCertificate
    (C : FiniteReturnCertificate27) (hvalid : C.Valid) :
    ReturnRanking27 (fun n => C.stateRank (C.stateOf n)) := by
  intro m n hret
  exact checkRankEdges_sound C.stateRank C.edges hvalid.1 _
    (hvalid.2 hret)

/-- Finite first-return certificate plus bad-orbit capture implies shortcut
Collatz. -/
theorem FINITE_RETURN_CERTIFICATE_27_IMPLIES_SHORTCUT_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (C : FiniteReturnCertificate27) (hvalid : C.Valid) :
    ShortcutCollatz :=
  BAD_CAPTURE_AND_RETURN_RANKING_27_IMPLIES_SHORTCUT_COLLATZ
    hCapture (fun n => C.stateRank (C.stateOf n))
    (returnRanking27_of_finiteCertificate C hvalid)

/-- Finite first-return certificate plus bad-orbit capture implies ordinary
Collatz. -/
theorem FINITE_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (C : FiniteReturnCertificate27) (hvalid : C.Valid) : Collatz :=
  BAD_CAPTURE_AND_RETURN_RANKING_27_IMPLIES_COLLATZ
    hCapture (fun n => C.stateRank (C.stateOf n))
    (returnRanking27_of_finiteCertificate C hvalid)

end FrontierSuper
