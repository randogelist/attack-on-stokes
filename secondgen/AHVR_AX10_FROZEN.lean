import PreLean.Spine.Admission.PAHVRSeries
import PreLean.Spine.Admission.PAHVRRelation

set_option autoImplicit false

namespace Secondgen.Admission.AHVRInputs

open AHVR.PrimeReconstruction

-- AX01. Odd-argument convergence half-plane

theorem AX01 (s : ℂ) (hs : -2 < s.re) (i : Index) :
    1 < (s + ((2 * i.1 + 3 : ℕ) : ℂ)).re :=
  Secondgen.Admission.ahvr_shift_re s hs i

-- AX02. Absolute summability of prime-power moments

theorem AX02 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ =>
      ‖LSeries.term (logWeightedCoeff χ k) s n‖) :=
  AHVR.PrimeReconstruction.primePowerMoment_summable_norm χ k hs

-- AX03. Exact prime-power moment reconstruction

theorem AX03 {q : ℕ} (χ : DirichletCharacter ℂ q)
    (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    HasSum (LSeries.term (logWeightedCoeff χ k) s)
      (primePowerMoment χ k s) :=
  AHVR.PrimeReconstruction.hasSum_primePowerMoment χ k hs

-- AX04. GP arithmetic row identification

theorem AX04 (k m r n : ℕ) :
    ((GP.weight n * GP.feature k m n : ℝ) : ℂ) *
        (point n : ℂ) ^ r =
      (-1 : ℂ) ^ m *
        LSeries.term (fun j => Complex.log (j : ℂ) ^ m)
          ((2 * (k + r) + 3 : ℕ) : ℂ) (n + 1) :=
  Secondgen.Admission.shifted_term k m r n

-- AX05. Mangoldt-weighted tangent reconstruction

theorem AX05 (I : Finset Index) (p : Poly)
    (s : ℂ) (hs : -2 < s.re) :
    HasSum
      (fun n : ℕ =>
        mangoldtBeta I p n / (((n + 1 : ℕ) : ℂ) ^ s))
      (PFunctional I p (ahvrTangent s)) :=
  Secondgen.Admission.ahvr_hasSum I p s hs

-- AX06. Euler germ and correction identity

theorem AX06 (s : ℂ) (hs : -2 < s.re) (i : Index) :
    ahvrGermJet s i =
      ahvrCorrectionJet s i - ahvrTangent s i :=
  Secondgen.Admission.ahvr_germ_jet_eq s hs i

-- AX07. Polynomial relation identification

theorem AX07 (p : Poly) :
    Relation p ↔ evalP p = 0 :=
  Secondgen.Admission.relation_iff_eval_eq_zero p

-- AX08. Independence annihilates relations

theorem AX08 (h : AlgebraicIndependent ℚ zetaJet)
    {p : Poly} (hp : Relation p) :
    p = 0 :=
  Secondgen.Admission.relation_zero_of_independent h hp

-- AX09. Minimal transverse relation

theorem AX09 (h : ¬ AlgebraicIndependent ℚ zetaJet) :
    ∃ p : Poly, Relation p ∧ p ≠ 0 ∧
      (∀ q : Poly, Relation q → q ≠ 0 →
        p.totalDegree ≤ q.totalDegree) ∧
      p.vars.Nonempty ∧
      ∀ i ∈ p.vars, gradient p i ≠ 0 :=
  Secondgen.Admission.exists_minimal_transverse_relation h

-- AX10. Full differential Euler pairing

theorem AX10 (I : Finset Index) (p : Poly)
    (s : ℂ) (hs : -2 < s.re) :
    PFunctional I p (ahvrTangent s) =
      PFunctional I p (ahvrCorrectionJet s) -
      PFunctional I p (ahvrGermJet s) :=
  Secondgen.Admission.ahvr_euler_pairing I p s hs

end Secondgen.Admission.AHVRInputs
