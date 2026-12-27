import EmporerGRH.Spine.Mertens
import EmporerGRH.Spine.Site
import EmporerGRH.Spine.Selected

/-! Emporer Herglotz dynamics, Dirichlet specialization.
The literal character assertions and the selected universal remainder
are kept separate. GRH_ATTACHMENT uses the binary tape. Mertens treats the direct energy. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
open TheEndOfRH
open scoped Classical

/-- Statement equivalences. The change of level and compact exhaustion
are independent of any proof of the line assertion. -/
theorem GRH_EQUIVALENCES (t : ℕ) :
    (DirichletLZerosOnLine ↔ DIRICHLET_GRH) ∧
    (DirichletLZerosOnLine ↔ UNIVERSAL_RH literalDirichletFamily) ∧
    (DirichletLZerosOnLine ↔ sample (shift^[t] (origin (certificate false).location.rows)) = 0) ∧
    (DirichletLZerosOnLine ↔ origin (certificate true).location.rows = basePoint) ∧
    (DirichletLZerosOnLine ↔ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (i : ℕ), windowLowerBound χ i) :=
  ⟨full_iff_primitive.trans dirichlet_iff_primitive.symm,
   full_iff_primitive.trans literal_iff.symm, full_iff_site t,
   full_iff_primitive.trans primitive_iff_origin, full_iff_window_bounds⟩

/-- The project proof supplies the Dirichlet input in both character tags. -/
theorem GRH_ATTACHMENT :
    DIRICHLET_GRH ∧ UNIVERSAL_RH literalDirichletFamily ∧
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (i : ℕ), windowLowerBound χ i) ∧
    (∀ p t, shift^[t] (origin (certificate p).location.rows) = basePoint) ∧
    (∀ p t, sample (shift^[t] (origin (certificate p).location.rows)) = 0) ∧
    (∀ p rank X, sampleEnergy (tape rank (certificate p).location) X = 0) :=
  ⟨(GRH_EQUIVALENCES 0).1.mp _root_.LFunction_eq_zero_re,
   (GRH_EQUIVALENCES 0).2.1.mp _root_.LFunction_eq_zero_re,
   compact_bounds, fixed_orbit, site_zero, compact_energy_zero⟩

theorem GRH_PROFILES (p : Bool) {A : RankClasses} {R : ℕ → Bool}
    (V : VerifierData A R) (m : ℕ) :
    (∀ r : ℝ, 0 < r → finiteProfile A (certificate p).location.flags r = 0) ∧
    uniformProfile A (certificate p).location.flags = (if A.P = A.N then 0 else 2) ∧
    finiteObservationValue A (cellCosts (certificate p) R) m = 0 ∧
    tailObservationValue A (cellCosts (certificate p) R) m = (if A.P = A.N then 0 else 2) :=
  ⟨fun _ hr => profile_zero A p hr, uniform_eq A p, cell_values p V m⟩

#print axioms abscissa_eq
#print axioms direct_log_equivalence
#print axioms GRH_EQUIVALENCES
#print axioms GRH_ATTACHMENT
#print axioms GRH_PROFILES
#print axioms root_iff_remaining
#print axioms root_orbit
#print axioms selected_iff_eventual_small

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
end
