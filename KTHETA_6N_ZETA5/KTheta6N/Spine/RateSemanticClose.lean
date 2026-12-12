import KTheta6N.Spine.MRateAE
import KTheta6N.Spine.LRateAggregate

/-!
# Semantic bridge from finite profile cells

This supplies an exact finite-partition bridge from verified cell formulae to
`NextProof.Rate.profileRate`. It does not assert that the supplied 4,522
rational pieces have been attached to actual profile cells. The cut locations,
cell shape, interval integrability and exact numerical attachment remain
explicit hypotheses. Candidate only: no local Lean compilation or axiom audit.
-/

open MeasureTheory Set intervalIntegral
open scoped BigOperators

namespace KTheta.RateSemanticClose
noncomputable section

/-- A finite concatenation of interval integrals. The orientations of the
intervals need not be ordered. Both kinds of integrability are explicit. -/
theorem integral_finite_partition (f : ℝ → ℝ) (cut : ℕ → ℝ) :
    ∀ N : ℕ,
      (∀ i ≤ N, IntervalIntegrable f volume (cut 0) (cut i)) →
      (∀ i < N, IntervalIntegrable f volume (cut i) (cut (i+1))) →
      (∫ x in cut 0..cut N, f x) =
        ∑ i ∈ Finset.range N, (∫ x in cut i..cut (i+1), f x) := by
  intro N
  induction N with
  | zero =>
      intro hp hc
      simp
  | succ N ih =>
      intro hp hc
      have hp' : ∀ i ≤ N, IntervalIntegrable f volume (cut 0) (cut i) := by
        intro i hi
        exact hp i (Nat.le_trans hi (Nat.le_succ N))
      have hc' : ∀ i < N, IntervalIntegrable f volume (cut i) (cut (i+1)) := by
        intro i hi
        exact hc i (Nat.lt_trans hi (Nat.lt_succ_self N))
      rw [Finset.sum_range_succ, ← ih hp' hc']
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hp N (Nat.le_succ N)) (hc N (Nat.lt_succ_self N))).symm

/-- The exact contribution associated with a profile cell whose open-cell
shape is `A + B/x`. -/
def cellValue (a b A B : ℝ) : ℝ :=
  A * (1/a - 1/b) + (B/2) * (1/a^2 - 1/b^2)

/-- If the actual profile has the stated open-cell forms, the cells cover
exactly the full target interval, and their exact integral values sum to the
supplied rational certificate, then the certificate is exactly the analytic
profile integral. Endpoint values need not agree with the open-cell forms.

The final `hdata` hypothesis is an explicit exact attachment of the existing
certificate to the cells; it is not implied by the certificate's rounding
checks. -/
theorem pieceTotal_eq_profileRate_of_cells
    (N : ℕ) (cut A B : ℕ → ℝ)
    (hfirst : cut 0 = 1/3) (hlast : cut N = 108)
    (hpos : ∀ i < N, 0 < cut i)
    (hincr : ∀ i < N, cut i < cut (i+1))
    (hshape : ∀ i < N, ∀ x ∈ Set.Ioo (cut i) (cut (i+1)),
      NextProof.Rate.profile x = A i + B i/x)
    (hprefix : ∀ i ≤ N, IntervalIntegrable
      (fun x : ℝ => NextProof.Rate.profile x / x^2) volume (cut 0) (cut i))
    (hcell : ∀ i < N, IntervalIntegrable
      (fun x : ℝ => NextProof.Rate.profile x / x^2) volume (cut i) (cut (i+1)))
    (hdata : (NextThree.Rate.pieceTotal : ℝ) =
      ∑ i ∈ Finset.range N, cellValue (cut i) (cut (i+1)) (A i) (B i)) :
    (NextThree.Rate.pieceTotal : ℝ) = NextProof.Rate.profileRate := by
  rw [hdata]
  unfold NextProof.Rate.profileRate
  rw [← hfirst, ← hlast]
  rw [integral_finite_partition _ cut N hprefix hcell]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < N := Finset.mem_range.mp hi
  exact (NextStage.RateAE.profile_cell_integral_Ioo
    (hpos i hi') (hincr i hi') (hshape i hi')).symm

/-- This finite-cell bridge supplies the exact semantic inequality expected by
the previously checked `middle_rate_of_certified_pieces` theorem. It does
not supply the separate local comparison or weighted-prime convergence. -/
theorem semantic_lower_of_cells
    (N : ℕ) (cut A B : ℕ → ℝ)
    (hfirst : cut 0 = 1/3) (hlast : cut N = 108)
    (hpos : ∀ i < N, 0 < cut i)
    (hincr : ∀ i < N, cut i < cut (i+1))
    (hshape : ∀ i < N, ∀ x ∈ Set.Ioo (cut i) (cut (i+1)),
      NextProof.Rate.profile x = A i + B i/x)
    (hprefix : ∀ i ≤ N, IntervalIntegrable
      (fun x : ℝ => NextProof.Rate.profile x / x^2) volume (cut 0) (cut i))
    (hcell : ∀ i < N, IntervalIntegrable
      (fun x : ℝ => NextProof.Rate.profile x / x^2) volume (cut i) (cut (i+1)))
    (hdata : (NextThree.Rate.pieceTotal : ℝ) =
      ∑ i ∈ Finset.range N, cellValue (cut i) (cut (i+1)) (A i) (B i)) :
    (NextThree.Rate.pieceTotal : ℝ) ≤ NextProof.Rate.profileRate := by
  exact le_of_eq (pieceTotal_eq_profileRate_of_cells N cut A B hfirst hlast
    hpos hincr hshape hprefix hcell hdata)

end
end KTheta.RateSemanticClose
