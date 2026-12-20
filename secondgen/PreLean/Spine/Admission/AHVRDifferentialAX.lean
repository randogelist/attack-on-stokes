import PreLean.Spine.Admission.PAHVRSeries
import PreLean.Spine.Admission.PAHVRRelation

/-!
# Reuse tests for the differential AHVR prime-power moments

The provider chain was built by secondgen-pahvrpnt-acbe0a9a91-e01.
Each test below applies an imported theorem. The new specializations are
checked independently of the differential goal and the OZDI receiver.
-/

set_option autoImplicit false

namespace Secondgen.Admission.DifferentialAX

open AHVR.PrimeReconstruction

/-- AX01. The unshifted odd argument lies in the convergence half-plane. -/
theorem odd_argument (a : Index) :
    1 < ((2 * a.1 + 3 : ℕ) : ℂ).re := by
  simpa only [zero_add] using ahvr_shift_re (0 : ℂ) (by norm_num [Complex.zero_re]) a

/-- AX02. Absolute summability at every raised logarithmic order. -/
theorem moment_summable_norm (a : Index) (N : ℕ) :
    Summable (fun n : ℕ => ‖LSeries.term
      (logWeightedCoeff (1 : DirichletCharacter ℂ 1) (N + a.2))
      ((2 * a.1 + 3 : ℕ) : ℂ) n‖) :=
  primePowerMoment_summable_norm (1 : DirichletCharacter ℂ 1)
    (N + a.2) (odd_argument a)

/-- AX03. The sum is the principal moment with order N + m. -/
theorem moment_hasSum (a : Index) (N : ℕ) :
    HasSum (LSeries.term
      (logWeightedCoeff (1 : DirichletCharacter ℂ 1) (N + a.2))
      ((2 * a.1 + 3 : ℕ) : ℂ))
      (primePowerMoment (1 : DirichletCharacter ℂ 1)
        (N + a.2) ((2 * a.1 + 3 : ℕ) : ℂ)) :=
  hasSum_primePowerMoment (1 : DirichletCharacter ℂ 1)
    (N + a.2) (odd_argument a)

/-- AX04. The GP atom n uses the Dirichlet index n + 1 and the signed jet. -/
theorem shifted_row (k m r n : ℕ) :
    ((GP.weight n * GP.feature k m n : ℝ) : ℂ) * (point n : ℂ) ^ r =
      (-1 : ℂ) ^ m * LSeries.term (fun j => Complex.log (j : ℂ) ^ m)
        ((2 * (k + r) + 3 : ℕ) : ℂ) (n + 1) :=
  shifted_term k m r n

/-- AX05. The Mangoldt series recovers the finite tangent pairing. -/
theorem tangent_hasSum (I : Finset Index) (p : Poly) (s : ℂ) (hs : -2 < s.re) :
    HasSum (fun n : ℕ => mangoldtBeta I p n / (((n + 1 : ℕ) : ℂ) ^ s))
      (PFunctional I p (ahvrTangent s)) :=
  ahvr_hasSum I p s hs

/-- AX06. Test the correction sign at the raised derivative order. -/
theorem raised_germ (a : Index) (N : ℕ) :
    ahvrGermJet 0 (a.1, N + a.2) =
      ahvrCorrectionJet 0 (a.1, N + a.2) - ahvrTangent 0 (a.1, N + a.2) :=
  ahvr_germ_jet_eq 0 (by norm_num [Complex.zero_re]) (a.1, N + a.2)

/-- AX07. The ideal relation means evaluation at the numerical jet is zero. -/
theorem relation_eval (p : Poly) : Relation p ↔ evalP p = 0 :=
  relation_iff_eval_eq_zero p

/-- AX08. Independence forces the polynomial itself to vanish. -/
theorem zero_relation (h : AlgebraicIndependent ℚ zetaJet)
    {p : Poly} (hp : Relation p) : p = 0 :=
  relation_zero_of_independent h hp

/-- AX09. Every occurring partial of the selected minimal relation is nonzero. -/
theorem minimal_relation (h : ¬ AlgebraicIndependent ℚ zetaJet) :
    ∃ p : Poly, Relation p ∧ p ≠ 0 ∧
      (∀ q : Poly, Relation q → q ≠ 0 → p.totalDegree ≤ q.totalDegree) ∧
      p.vars.Nonempty ∧ ∀ i ∈ p.vars, gradient p i ≠ 0 :=
  exists_minimal_transverse_relation h

#print axioms odd_argument
#print axioms moment_summable_norm
#print axioms moment_hasSum
#print axioms shifted_row
#print axioms tangent_hasSum
#print axioms raised_germ
#print axioms relation_eval
#print axioms zero_relation
#print axioms minimal_relation

end Secondgen.Admission.DifferentialAX
