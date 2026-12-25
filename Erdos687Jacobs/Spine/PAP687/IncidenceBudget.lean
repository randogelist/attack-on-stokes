import Spine.PAP687.SparseDual

/-!
PAP-687 downstream prelean: centered incidence and selected
occupancy discrepancy.

The finite types abstract primes, residue classes, and the sifted
population. The arithmetic specialization supplies the hit relation
and the density 1/p.
-/

noncomputable section

namespace Erdos687Jacobs.Spine.PAP687

variable {P B S : Type*}
variable [Fintype P] [Fintype B] [Fintype S]

/-- Whether population element n hits residue r at prime-index p. -/
variable (hit : P → B → S → Prop) [DecidableRel (fun q : P × B => True)]

/-- Centered incidence entry with a supplied real density. -/
def centeredIncidenceEntry
    (hit : P → B → S → Prop) (density : P → ℝ)
    (p : P) (r : B) (n : S) : ℂ :=
  (if hit p r n then (1 : ℂ) else 0) - (density p : ℂ)

/-- The selected centered discrepancy at one prime-index. -/
def selectedDiscrepancy
    (hit : P → B → S → Prop) (density : P → ℝ)
    (p : P) (r : B) : ℂ :=
  ∑ n : S, centeredIncidenceEntry hit density p r n

/-- The selected signed discrepancy over all prime indices. -/
def totalSelectedDiscrepancy
    (hit : P → B → S → Prop) (density : P → ℝ)
    (b : P → B) (eps : P → ℂ) : ℂ :=
  ∑ p : P, selectedDiscrepancy hit density p (b p) * star (eps p)

/-- The incidence pairing against the sparse dual vector. -/
def incidenceSparsePairing
    (hit : P → B → S → Prop) (density : P → ℝ)
    (b : P → B) (eps : P → ℂ) : ℂ :=
  selectedDualPairing
    (centeredIncidenceEntry hit density)
    (fun _ => 1) b eps

/-- Exact finite identity: sparse incidence pairing is the signed
sum of the selected occupancy discrepancies. -/
theorem incidenceSparsePairing_eq_discrepancy
    (hit : P → B → S → Prop) (density : P → ℝ)
    (b : P → B) (eps : P → ℂ) :
    incidenceSparsePairing hit density b eps =
      totalSelectedDiscrepancy hit density b eps := by
  classical
  unfold incidenceSparsePairing selectedDualPairing
    totalSelectedDiscrepancy selectedDiscrepancy
  simp [Finset.mul_sum]

end Erdos687Jacobs.Spine.PAP687
