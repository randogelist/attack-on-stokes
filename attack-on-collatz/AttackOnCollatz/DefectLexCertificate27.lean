import AttackOnCollatz.Constructive27
import AttackOnCollatz.AffineDefectValuation
import FrontierSuper.LexReturnCertificate27

/-!
# Finite defect-valuation certificates for first returns to `20 mod 27`

This is the concrete receiver for the verified affine and valuation kernels.
A certificate assigns each finite residue state

* a coarse natural phase rank;
* a nonnegative affine defect `slope[state] * n + offset[state]`.

Each listed return edge is either:

* a strict phase drop; or
* an equal-phase depth edge carrying a positive dyadic exponent, an odd
  multiplier, and an exact multiplicative transport of the two state defects.

The Boolean checker verifies all finite conditions.  The coverage theorem
remains explicit: every actual first return must match one listed edge and, on
an equal-phase edge, satisfy the stated defect transport and nonzero side
conditions.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- One finite phase/depth edge. `target` and `source` refer to residue states. -/
structure DefectLexReturnEdge27 (stateCount : ℕ) where
  target : Fin stateCount
  source : Fin stateCount
  kind : FrontierSuper.LexReturnEdgeKind27
  exponent : ℕ
  oddMultiplier : ℕ

/-- Finite data for a phase plus two-adic defect certificate. -/
structure DefectLexReturnCertificate27 where
  stateCount : ℕ
  stateCount_pos : 0 < stateCount
  phaseRank : Fin stateCount → ℕ
  defectSlope : Fin stateCount → ℕ
  defectOffset : Fin stateCount → ℕ
  edges : List (DefectLexReturnEdge27 stateCount)

namespace DefectLexReturnCertificate27

/-- Residue state of an input. -/
def stateOf (C : DefectLexReturnCertificate27) (n : ℕ) : Fin C.stateCount :=
  ⟨n % C.stateCount, Nat.mod_lt n C.stateCount_pos⟩

/-- State-dependent affine fixed-point defect. -/
def defect (C : DefectLexReturnCertificate27) (n : ℕ) : ℕ :=
  C.defectSlope (C.stateOf n) * n + C.defectOffset (C.stateOf n)

/-- Fine component of the lexicographic return measure. -/
def depth (C : DefectLexReturnCertificate27) (n : ℕ) : ℕ :=
  padicValNat 2 (C.defect n)

/-- Executable finite condition attached to one edge. -/
def checkEdge (C : DefectLexReturnCertificate27)
    (e : DefectLexReturnEdge27 C.stateCount) : Bool :=
  match e.kind with
  | .phase => decide (C.phaseRank e.target < C.phaseRank e.source)
  | .depth =>
      decide (C.phaseRank e.target = C.phaseRank e.source) &&
        (decide (0 < e.exponent) && decide (¬ 2 ∣ e.oddMultiplier))

/-- Check every edge in the finite table. -/
def checkEdges (C : DefectLexReturnCertificate27) :
    List (DefectLexReturnEdge27 C.stateCount) → Bool
  | [] => true
  | e :: es => C.checkEdge e && C.checkEdges es

/-- Executable part of the certificate. -/
def check (C : DefectLexReturnCertificate27) : Bool :=
  C.checkEdges C.edges

/-- Dynamic obligation associated to one listed edge. -/
def EdgeCompatible (C : DefectLexReturnCertificate27)
    (e : DefectLexReturnEdge27 C.stateCount) (m n : ℕ) : Prop :=
  C.stateOf m = e.target ∧
  C.stateOf n = e.source ∧
  match e.kind with
  | .phase => True
  | .depth =>
      C.defect m ≠ 0 ∧
      C.defect n ≠ 0 ∧
      2 ^ e.exponent * C.defect m = e.oddMultiplier * C.defect n

/-- Every actual first return must be represented by one listed edge. -/
def CoversFirstReturns (C : DefectLexReturnCertificate27) : Prop :=
  ∀ ⦃m n : ℕ⦄, FirstReturn27 m n →
    ∃ e ∈ C.edges, C.EdgeCompatible e m n

/-- Validity combines the Boolean finite check and the complete first-return
coverage theorem. -/
def Valid (C : DefectLexReturnCertificate27) : Prop :=
  C.check = true ∧ C.CoversFirstReturns

end DefectLexReturnCertificate27

/-- Soundness of the recursive finite edge checker. -/
theorem defectLexCheckEdges_sound (C : DefectLexReturnCertificate27) :
    ∀ edges : List (DefectLexReturnEdge27 C.stateCount),
      C.checkEdges edges = true →
      ∀ e ∈ edges, C.checkEdge e = true := by
  intro edges
  induction edges with
  | nil =>
      intro _ e he
      simp at he
  | cons head tail ih =>
      intro hcheck e he
      simp only [DefectLexReturnCertificate27.checkEdges,
        Bool.and_eq_true] at hcheck
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact hcheck.1
      · exact ih hcheck.2 e he

/-- A valid finite defect certificate induces the required lexicographic
phase/depth measure. -/
theorem natLexReturnMeasure27_of_defectCertificate
    (C : DefectLexReturnCertificate27) (hvalid : C.Valid) :
    NatLexReturnMeasure27
      (fun n => C.phaseRank (C.stateOf n)) C.depth := by
  intro m n hret
  obtain ⟨e, he, hcomp⟩ := hvalid.2 hret
  unfold DefectLexReturnCertificate27.EdgeCompatible at hcomp
  rcases hcomp with ⟨hm, hn, hdynamic⟩
  have hedge : C.checkEdge e = true :=
    defectLexCheckEdges_sound C C.edges hvalid.1 e he
  unfold DefectLexReturnCertificate27.checkEdge at hedge
  cases hkind : e.kind with
  | phase =>
      simp only [hkind] at hedge hdynamic
      apply Prod.lex_def.mpr
      left
      have hphase := of_decide_eq_true hedge
      simpa [hm, hn] using hphase
  | depth =>
      simp only [hkind, Bool.and_eq_true] at hedge hdynamic
      apply Prod.lex_def.mpr
      right
      constructor
      · have hphase := of_decide_eq_true hedge.1
        simpa [hm, hn] using hphase
      · unfold DefectLexReturnCertificate27.depth
        exact padicValNat_two_lt_of_dyadic_transport
          (of_decide_eq_true hedge.2.1)
          (of_decide_eq_true hedge.2.2)
          hdynamic.1 hdynamic.2.1 hdynamic.2.2

/-- Finite defect-valuation certificate plus bad-orbit capture implies the root
Collatz conjecture. -/
theorem DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hCapture : BadOrbitHitsTwentyModTwentySeven)
    (C : DefectLexReturnCertificate27) (hvalid : C.Valid) :
    CollatzConjecture :=
  NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
    hCapture (fun n => C.phaseRank (C.stateOf n)) C.depth
    (natLexReturnMeasure27_of_defectCertificate C hvalid)

/-- The two explicit capture inputs plus one finite defect-valuation certificate
imply the root Collatz conjecture. -/
theorem MONKS_AND_DEFECT_LEX_RETURN_CERTIFICATE_27_IMPLIES_COLLATZ
    (hdiv : DivergentOrbitHitsTwentyModTwentySeven)
    (hcycle : NontrivialCycleHitsTwentyModTwentySeven)
    (C : DefectLexReturnCertificate27) (hvalid : C.Valid) :
    CollatzConjecture :=
  MONKS_AND_NAT_LEX_MEASURE_27_IMPLIES_COLLATZ
    hdiv hcycle (fun n => C.phaseRank (C.stateOf n)) C.depth
    (natLexReturnMeasure27_of_defectCertificate C hvalid)

end AttackOnCollatz
