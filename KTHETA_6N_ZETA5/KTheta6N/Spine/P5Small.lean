import KTheta6N.Spine.P4Factor
import KTheta6N.Spine.P3Arch

/-!
# Small-prime input after the exact factorial scaling

Candidate prepared for the external Windows Lean build.  The imported
`Phase4Factor.concrete_scale` has passed the native compiler and axiom audit.
The exact determinant is therefore available for every `n`, including zero.
The p-adic entry estimate is still an explicit hypothesis and is not proved
by this file.  In particular, the small-prime input has not disappeared.
-/

open Filter Polynomial
open scoped BigOperators

noncomputable section
namespace KTheta.Phase5Small

/-- The explicit symmetric matrix has exactly the frozen determinant;
the factorial normalization is supplied by the previously audited result. -/
theorem concreteMatrix_det (n : ℕ) :
    (Phase3Small.concreteMatrix n).det = Family.F n :=
  Phase3Small.concreteMatrix_det n (Phase4Factor.concrete_scale n)

/-- Numerator polynomial for a concrete matrix entry, after moving both
diagonal row scalings inside the linear moment functional. -/
def entryNumerator (n : ℕ) (i j : Fin (6*n)) : ℚ[X] :=
  C (Phase3Small.entryScale n * Phase3Small.rowCoefficient i.val *
    Phase3Small.rowCoefficient j.val) *
    (Family.D n ^ 5 * Phase3Small.monicRow i.val * Phase3Small.monicRow j.val)

/-- Each actual matrix entry is the moment functional applied to its
explicit scaled numerator. -/
theorem concreteMatrix_entry (n : ℕ) (i j : Fin (6*n)) :
    Phase3Small.concreteMatrix n i j = Apery.μX (8*n) (entryNumerator n i j) := by
  unfold entryNumerator
  rw [NormMiddle.muX_C_mul]
  simp only [Phase3Small.concreteMatrix, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.of_apply, map_mul]
  ring

/-- A concrete entry has the target depth if its explicit pulled-back
numerator has the stated polynomial-part and pole-residue estimates. These
three estimates are genuine hypotheses; this theorem does not prove them. -/
theorem concreteMatrix_entry_of_pullback_parts (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hdegree : (Apery.polyPart (Apery.pull (8*n) (entryNumerator n i j))
      (Apery.PlK (8*n))).natDegree ≤ 34*n+1)
    (hvalues : ∀ m ≤ 34*n+1,
      Apery.VG p ((Apery.polyPart (Apery.pull (8*n) (entryNumerator n i j))
        (Apery.PlK (8*n))).eval (m : ℚ))
          (-(2 * (Nat.log p (34*n+2) : ℚ))))
    (hresidue : ∀ r ∈ Apery.PlK (8*n),
      Apery.VG p (Apery.resP (Apery.pull (8*n) (entryNumerator n i j))
        (Apery.PlK (8*n)) r) (-(Nat.log p (34*n+2) : ℚ))) :
    Apery.GV p (Phase3Small.concreteMatrix n i j) (CustomSmallEntry.entryDepth n p) := by
  rw [concreteMatrix_entry]
  exact Phase2Small.actual_muX_depth_of_bounded_parts n p _ hdegree hvalues hresidue

/-- The one remaining small-band premise in this construction: a uniform
Gauss lower bound for each entry of the specific matrix, with the exact
frozen depth. No determinant or factorial-product premise is included. -/
def ConcreteMatrixEntryDepth : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → 108*p ≤ n →
    ∀ i j, Apery.GV p (Phase3Small.concreteMatrix n i j)
      (CustomSmallEntry.entryDepth n p)

/-- The entry bounds alone imply the formerly two-part concrete hypothesis. -/
theorem concreteEntryBounds_of_entryDepth (h : ConcreteMatrixEntryDepth) :
    Phase3Small.ConcreteEntryBounds :=
  ⟨Phase4Factor.concrete_scale, h⟩

/-- The small-prime coefficient input follows from the remaining explicit
matrix-entry valuation bounds. These bounds are not established here. -/
theorem frozenSmall_of_matrix_entry_depth (h : ConcreteMatrixEntryDepth) :
    CustomSmall.FrozenSmallCoefficientBound :=
  Phase3Small.frozenSmall_of_concrete_entries (concreteEntryBounds_of_entryDepth h)

/-- Existing conditional root with its small-prime input replaced by the
specific entry valuation estimate. All other inputs remain explicit. -/
theorem irrational_of_matrix_entry_depth
    (hsmall : ConcreteMatrixEntryDepth)
    (hmiddle : CustomChain.MiddleCoefficients)
    (hhigh : CustomChain.HighCoefficients)
    (htail : CustomChain.TailCoefficients)
    (hconfig : CustomChain.Arch.FrozenConfigurationBound 0 (-Phase3.Arch.capEnergy))
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ)))
    (C : ℝ) (hC : 0 ≤ C) (hc : Phase2.Rates.HighProfileComparison C) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  Phase3.Arch.irrational_of_canonical_configuration
    (frozenSmall_of_matrix_entry_depth hsmall) hmiddle hhigh htail hconfig
    hmiddleRate C hC hc

end KTheta.Phase5Small
end
