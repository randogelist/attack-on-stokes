import EmporerAllDimensions.HerglotzDynamics.Next.Spine.Arithmetic
import EmporerAllDimensions.HerglotzDynamics.Next.Spine.Joint
import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX47
import EmporerAllDimensions.HerglotzDynamics.Cross.main

/-! BX39–BX47. The disk, search, geometric and verifier inputs are
parameters. The cell observation is defined here without an assumed
time-uniform approximation, a peak premise or a limiting distribution. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next
open Filter Topology
open scoped Classical

def cellCosts (C : DiskCertificates) (R : ℕ → Bool) :=
  cellKernel.observe C.location.rows (verifierOutput R)

/-- Equations (96), (97), (100), (101) and (106) on one scalar record.
Only the supplied family and rank classes enter the two indicators. -/
theorem EMPORER_HERGLOTZ_NEXT (C : DiskCertificates) {A : RankClasses}
    {R : ℕ → Bool} (V : VerifierData A R) (m : ℕ) :
    (C.location.Line ↔ sample (origin C.location.rows) = 0) ∧
    (C.location.Line ↔ origin C.location.rows = basePoint) ∧
    (∀ g, IsGreatest ((cellCosts C R g) '' Set.Ici m)
      (uniformCost C.location.flags (verifierOutput R) g)) ∧
    finiteObservationValue A (cellCosts C R) m = (if C.location.Line then 0 else 1) ∧
    tailObservationValue A (cellCosts C R) m =
      (if C.location.Line then 0 else 1) + (if A.P = A.N then 0 else 2) ∧
    tailObservationValue A (cellCosts C R) m - finiteObservationValue A (cellCosts C R) m =
      (if A.P = A.N then 0 else 2) ∧
    ((∃ g ∈ A.P, ∀ l ≥ m, cellCosts C R g l ≤ 1) ↔ A.P = A.N) ∧
    (∀ g l u, |u - cellCosts C R g l| ≤ 1/4 →
      |u - heatMoving shellRank C.location.rows (verifierOutput R) g l| < 1/2) := by
  have H : ObservationData C.location.flags (verifierOutput R) (cellCosts C R) m :=
    cell_observation C _ _
  refine ⟨(CERTIFICATE_SITE C).1, (CERTIFICATE_SITE C).2, H.peak, ?_, ?_,
    observation_gap V H, one_machine_iff V H, fun g l u => cell_noise _ _ g l u⟩
  · rw [finite_observation_eq A H, location_indicator]
  · rw [tail_observation_eq A H, verifier_uniform_profile V, CROSS_INDICATORS]

theorem CELL_CLASS_DIFFERENCE (C : DiskCertificates) {A T : RankClasses}
    {R : ℕ → Bool} (V : VerifierData A R) (W : VerifierData T R)
    (hsub : A.P ⊆ T.P) (hsame : T.N = A.N) (m : ℕ) :
    (tailObservationValue A (cellCosts C R) m - finiteObservationValue A (cellCosts C R) m) -
      (tailObservationValue T (cellCosts C R) m - finiteObservationValue T (cellCosts C R) m) =
        if A.P ≠ T.P ∧ T.P = A.N then 2 else 0 :=
  intermediate_gap V W (cell_observation C (verifierOutput R) m) hsub hsame

/-- For the arithmetic sector the same data feed both the finite
rational checks and the explicit heat observation. The search index
enumerates candidates, with no machine complexity claim. -/
theorem POLYGON_CELL_TEST (P : PolygonFamily) {A : RankClasses}
    {R : ℕ → Bool} (V : VerifierData A R) (m : ℕ) :
    let D := cellKernel.observe P.search.rows (verifierOutput R)
    ((∀ j i n h, (P.input j i n h).check n h = false) ↔
      sample (chart (binaryCube P.search.record)) = 0) ∧
    ((∀ j i n h, (P.input j i n h).check n h = false) ↔
      finiteObservationValue A D m = 0) ∧
    (tailObservationValue A D m - finiteObservationValue A D m =
      if A.P = A.N then 0 else 2) := by
  let D := cellKernel.observe P.search.rows (verifierOutput R)
  have he : P.search.allLine ↔ ∀ j i n h, (P.input j i n h).check n h = false :=
    polygon_family_iff P
  have H : ObservationData P.search.flags (verifierOutput R) D m :=
    cellKernel.observation_data P.search.rows_mono P.search.stabilizes cell_decay _ _
  refine ⟨he.symm.trans P.search.line_iff_sample, ?_, observation_gap V H⟩
  change _ ↔ finiteObservationValue A D m = 0
  rw [finite_observation_eq A H, badFlag_eq_zero_iff]
  exact he.symm.trans P.search.flags_iff

#print axioms POLYGON_CELL_TEST
#print axioms DiskCertificates.running_eventually
#print axioms DiskCertificates.rows_mono
#print axioms Winding.error_decay
#print axioms Winding.Square.wind_exact
#print axioms Winding.no_certificate_iff
#print axioms polygon_check_iff
#print axioms polygon_family_iff
#print axioms selected_polygon_iff
#print axioms cyclotomic_descent
#print axioms selected_iff
#print axioms FieldSearch.allLine_iff_nonhalting
#print axioms FIELD_CERTIFICATE_SITE
#print axioms CERTIFICATE_SITE
#print axioms projection_indicator
#print axioms ShellKernel.peak_tail
#print axioms reading_contraction
#print axioms verifier_preserves_iff
#print axioms verifier_finite_profile
#print axioms verifier_uniform_profile
#print axioms observation_gap
#print axioms one_machine_iff
#print axioms compression_forces
#print axioms adjoint_lift
#print axioms forward_loss
#print axioms smooth_decay
#print axioms reverse_estimate
#print axioms reverse_sharp
#print axioms no_section
#print axioms SUPPORT_OBSTRUCTION
#print axioms cell_envelope
#print axioms cell_noise
#print axioms cell_observation
#print axioms CELL_CLASS_DIFFERENCE
#print axioms EMPORER_HERGLOTZ_NEXT

end EmporerAllDimensions.HerglotzDynamics.Cross.Next
end
