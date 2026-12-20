import LeanerEndpointMap.Spine.Frontdoor
import LeanerEndpointMap.Spine.ZeroLines
import LeanerEndpointMap.Spine.PrimeAnalysis
import LeanerEndpointMap.Spine.PrimeArithmetic
import LeanerEndpointMap.Spine.Transcendence
import LeanerEndpointMap.Spine.OddRay
import LeanerEndpointMap.Spine.Density
import LeanerEndpointMap.Spine.Recovery
import LeanerEndpointMap.Spine.Fluid

/-! One import surface for 51 existing declarations. Each spine module
prints the full names, types and axiom dependencies for its own list.
These extra examples check the interfaces most prone to scope confusion. -/

set_option autoImplicit false

namespace LeanerEndpointMap

example (b : ℕ) (hb : 2 ≤ b) : NumberTheory.Frontdoor.Statement b :=
  NumberTheory.Frontdoor.frontdoor_native b hb

example : _root_.RiemannHypothesis := _root_.riemannHypothesis
example : _root_.RiemannHypothesis := RHRed.RadialOrbit.closedRH

example (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (h0 : 0 < s.re) (h1 : s.re < 1) (hz : DirichletCharacter.LFunction χ s = 0) :
    s.re = 1 / 2 :=
  LFunction_eq_zero_re q χ s h0 h1 hz

example (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ)
    (h : 1 / 2 < s.re) (hp : χ ≠ 1 ∨ s ≠ 1) :
    DirichletCharacter.LFunction χ s ≠ 0 :=
  LFunction_ne_zero_of_half_lt_re q χ s h hp

open Secondgen.Admission.OZDIAsym Secondgen.Admission.OZDIAsym.OddSpecialisation in
example {A : Set ℕ} (hA : A.Infinite) :
    AlgebraicIndependent (RatFunc ℂ) (jetGerm A) :=
  jets_independent hA

open Secondgen.Admission in
example : AlgebraicIndependent ℚ zetaJet ↔ AHVRFiniteInequality :=
  algebraicIndependent_iff_ahvr_finite_inequality

open FrontierPrime.Expanded in
example (h : E09_Family) :
    E02_DepthStatement ∧ E03_HitStatement ∧ (CX_DedekindGRH → E15_RealTailStatement) :=
  FRONTIER_PRIME_FINAL_OF_E09 h

end LeanerEndpointMap
