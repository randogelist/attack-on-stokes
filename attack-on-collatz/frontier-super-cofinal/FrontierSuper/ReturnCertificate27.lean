import FrontierSuper.FirstReturn27

/-!
# Finite residue ranking certificates for first returns to `20 mod 27`

This module separates the remaining constructive work into two parts:

1. a finite residue-state graph whose rank inequalities are checked by
   reduction;
2. an explicit coverage theorem saying that every genuine first return induces
   one of the listed residue edges.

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

/-- Entirely finite data: one positive modulus, one rank table on its residue
states, and one finite list of allowed `(target, source)` edges. -/
structure FiniteReturnCertificate27 where
  stateCount : ℕ
  stateCount_pos : 0 < stateCount
  stateRank : Fin stateCount → ℕ
  edges : List (Fin stateCount × Fin stateCount)

namespace FiniteReturnCertificate27

/-- The state of an integer is its residue modulo the certificate modulus. -/
def stateOf (C : FiniteReturnCertificate27) (n : ℕ) : Fin C.stateCount :=
  ⟨n % C.stateCount, Nat.mod_lt n C.stateCount_pos⟩

/-- Executable part of the certificate. -/
def check (C : FiniteReturnCertificate27) : Bool :=
  checkRankEdges C.stateRank C.edges

/-- Every genuine first return must be represented by a listed residue edge. -/
def CoversFirstReturns (C : FiniteReturnCertificate27) : Prop :=
  ∀ ⦃m n : ℕ⦄, FirstReturn27 m n →
    (C.stateOf m, C.stateOf n) ∈ C.edges

/-- A valid finite certificate combines the decidable edge-rank check with the
mathematical residue-transition coverage obligation. -/
def Valid (C : FiniteReturnCertificate27) : Prop :=
  C.check = true ∧ C.CoversFirstReturns

end FiniteReturnCertificate27

/-- A valid finite residue certificate induces the required ranking of all
natural inputs through their residue states. -/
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
