import FRONTDOOR_SPECIALISATION_2.KINGS_THEOREM.KX_UNIFORM_POLYNOMIAL_EXCLUSION.CONDITIONAL_SUB_PACKAGE_MAIN

/-! KX05 standalone source. All upstream conditions remain explicit.
No native work pass is claimed by this new source. -/
noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.Kings

open NumberTheory.FrontdoorSpecialisation2

/-- The actual algebraically dependent codes, not an arbitrary exceptional
superset. This definition uses the same readout as the frozen KINGS target. -/
def kx05BadCodes (K : Type*) [Field K] [Algebra K ℂ] (b : ℕ) :
    Set (FrontdoorCode b 1) :=
  {c | ¬ AlgebraicIndependent K (dirichletLSeries b 1 c)}

/-- Any exceptional superset from the public endpoint bounds the exact set
of dependent codes. -/
theorem kx05_badCodes_countable_of_endpoint
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hEndpoint : KX05Endpoint K) (b : ℕ) (hb : 2 ≤ b) :
    (kx05BadCodes K b).Countable := by
  classical
  obtain ⟨B, hB, hgood⟩ := hEndpoint b hb
  apply hB.mono
  intro c hc
  change ¬ AlgebraicIndependent K (dirichletLSeries b 1 c) at hc
  by_contra hn
  exact hc (hgood c hn)

/-- The existential public condition is equivalent to countability of
the canonical bad-code set. No assumption of the desired result is hidden. -/
theorem kx05_endpoint_iff_badCodes_countable
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K] :
    KX05Endpoint K ↔
      ∀ b : ℕ, 2 ≤ b → (kx05BadCodes K b).Countable := by
  classical
  constructor
  · intro h b hb
    exact kx05_badCodes_countable_of_endpoint K h b hb
  · intro h b hb
    refine ⟨kx05BadCodes K b, h b hb, ?_⟩
    intro c hc
    by_contra hdep
    exact hc hdep

/-- Canonical real exception set: the image of all dependent full-family
codes. Injectivity of the value map is not needed. -/
def kx05BadParameters (K : Type*) [Field K] [Algebra K ℂ] (b : ℕ) : Set ℝ :=
  (fun c : FrontdoorCode b 1 => NumberTheory.Frontdoor.value b c.val) ''
    kx05BadCodes K b

theorem kx05_badParameters_countable
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hEndpoint : KX05Endpoint K) (b : ℕ) (hb : 2 ≤ b) :
    (kx05BadParameters K b).Countable := by
  exact (kx05_badCodes_countable_of_endpoint K hEndpoint b hb).image _

theorem kx05_badParameters_subset_full
    (K : Type*) [Field K] [Algebra K ℂ] (b : ℕ) :
    kx05BadParameters K b ⊆ NumberTheory.Frontdoor.H b 1 := by
  rintro x ⟨c, _, rfl⟩
  exact ⟨c.val, c.property, rfl⟩

/-- Every real exceptional set giving independence for every full-family
code must contain the canonical image. This is minimality for the
full-family independence condition, not for the weaker trdeg conclusion. -/
theorem kx05_badParameters_minimal
    (K : Type*) [Field K] [Algebra K ℂ] (b : ℕ) (E : Set ℝ)
    (hgood : ∀ c : FrontdoorCode b 1,
      NumberTheory.Frontdoor.value b c.val ∉ E →
        AlgebraicIndependent K (dirichletLSeries b 1 c)) :
    kx05BadParameters K b ⊆ E := by
  classical
  rintro x ⟨c, hc, rfl⟩
  change ¬ AlgebraicIndependent K (dirichletLSeries b 1 c) at hc
  by_contra hn
  exact hc (hgood c hn)

/-- The very same canonical exception set works for every sigma in [0,1].
The admission proof changes, but the code readout is definitionally equal. -/
theorem kx05_uniform_canonical_of_endpoint
    (K : Type*) [Field K] [Algebra K ℂ] [Countable K]
    (hAdmission : CoarseCodeAdmission) (hEndpoint : KX05Endpoint K) :
    UniformAlgebraicIndependence K := by
  classical
  intro b hb
  refine ⟨kx05BadParameters K b,
    kx05_badParameters_countable K hEndpoint b hb,
    kx05_badParameters_subset_full K b, ?_⟩
  intro σ hs ht c hc
  let d : FrontdoorCode b 1 :=
    ⟨c.val, hAdmission b σ hb hs ht c.val c.property⟩
  have hd : d ∉ kx05BadCodes K b := by
    intro hd'
    exact hc ⟨d, hd', rfl⟩
  have hAI : AlgebraicIndependent K (dirichletLSeries b 1 d) := by
    by_contra hdep
    exact hd hdep
  exact hAI

end NumberTheory.FrontdoorSpecialisation2.Kings
