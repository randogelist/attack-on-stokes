import PARTIAL_SCHANUEL.Core_uncompiled
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Perfect
import Mathlib.Topology.DiscreteSubset

open Set Filter Topology

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

theorem branchDomain_convex (rho : ℝ) : Convex ℝ (branchDomain rho) := by
  intro x hx y hy a b ha hb hab
  change 1 < x.re + rho * Real.log rho at hx
  change 1 < y.re + rho * Real.log rho at hy
  change 1 < (a • x + b • y).re + rho * Real.log rho
  rw [Complex.add_re, Complex.smul_re, Complex.smul_re]
  have hpos : 0 < a * (x.re + rho * Real.log rho - 1) +
      b * (y.re + rho * Real.log rho - 1) := by
    rcases lt_or_eq_of_le ha with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos h (by linarith))
        (mul_nonneg hb (by linarith))
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (by linarith))
        (mul_pos hb' (by linarith))
  simp only [smul_eq_mul]
  nlinarith [congrArg (fun t : ℝ => t * (rho * Real.log rho - 1)) hab]

theorem branchDomain_nonempty (rho : ℝ) : (branchDomain rho).Nonempty := by
  refine ⟨((2 - rho * Real.log rho : ℝ) : ℂ), ?_⟩
  change 1 < (((2 - rho * Real.log rho : ℝ) : ℂ).re) + rho * Real.log rho
  rw [Complex.ofReal_re]
  linarith

theorem branchDomain_connected (rho : ℝ) : IsConnected (branchDomain rho) :=
  ⟨branchDomain_nonempty rho, (branchDomain_convex rho).isPreconnected⟩


/-- The branch half-plane has two distinct points. -/
theorem branchDomain_nontrivial (rho : ℝ) : (branchDomain rho).Nontrivial := by
  refine ⟨((2 - rho * Real.log rho : ℝ) : ℂ), ?_, ((3 - rho * Real.log rho : ℝ) : ℂ), ?_, ?_⟩
  · change 1 < (2 - rho * Real.log rho) + rho * Real.log rho
    linarith
  · change 1 < (3 - rho * Real.log rho) + rho * Real.log rho
    linarith
  · intro h
    have h' := congrArg Complex.re h
    have h'' : (2 - rho * Real.log rho : ℝ) = 3 - rho * Real.log rho := by
      simpa using h'
    linarith

/-- The actual branch domain is preperfect: every point is an accumulation
point of the domain. This is stronger than mere nonemptiness. -/
theorem branchDomain_preperfect (rho : ℝ) :
    Preperfect (branchDomain rho) :=
  (branchDomain_convex rho).isPreconnected.preperfect_of_nontrivial
    (branchDomain_nontrivial rho)

/-- The codiscrete filter used by the meromorphic function field is
nontrivial on the actual FDSP₂ half-plane. -/
theorem branchDomain_not_discrete (rho : ℝ) :
    ¬ IsDiscrete (branchDomain rho) := by
  intro hdis
  obtain ⟨x, hx⟩ := branchDomain_nonempty rho
  have hacc := branchDomain_preperfect rho x hx
  have hbot := (isDiscrete_iff_nhdsNE.mp hdis) x hx
  have hne : (𝓝[≠] x ⊓ 𝓟 (branchDomain rho)).NeBot := by
    simpa [AccPt] using hacc
  exact hne.ne hbot

theorem branchDomain_codiscrete_neBot (rho : ℝ) :
    (codiscreteWithin (branchDomain rho)).NeBot := by
  apply neBot_iff.mpr
  rw [codiscreteWithin_eq_bot_iff]
  exact branchDomain_not_discrete rho

/-- All domain hypotheses required by the meromorphic function field
construction are discharged for the actual FDSP₂ domain. -/
theorem branchDomain_field_context (rho : ℝ) :
    IsConnected (branchDomain rho) ∧
      (codiscreteWithin (branchDomain rho)).NeBot :=
  ⟨branchDomain_connected rho, branchDomain_codiscrete_neBot rho⟩

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel
