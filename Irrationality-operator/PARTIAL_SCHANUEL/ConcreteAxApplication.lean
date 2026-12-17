import PARTIAL_SCHANUEL.ConcreteAxGenerators
import PARTIAL_SCHANUEL.AxOneDerivationInterface

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

/-- The explicit one-derivation Ax theorem, followed by the concrete finite
generator argument, produces exactly n+1 independent observations among
the value and exponential rows. -/
theorem ax_finite_observation_labels
    (hAx : AxOneDerivationTheorem)
    {K : Type*} [Field K] [CharZero K] [Algebra ℂ K]
    (D : Derivation ℂ K K)
    (hconst : ∀ z : K, D z = 0 → ∃ c : ℂ, algebraMap ℂ K c = z)
    (n : ℕ) (hn : 0 < n)
    (x y : Fin n → K)
    (hy : ∀ i, y i ≠ 0)
    (hdy : ∀ i, D (y i) = y i * D (x i))
    (hmod : ∀ q : Fin n → ℚ,
      (∑ i, (q i : ℂ) • x i) ∈ Set.range (algebraMap ℂ K) → q = 0) :
    ∃ J : Finset (Fin n × Bool),
      J.card = n + 1 ∧
      AlgebraicIndependent ℂ
        (fun j : J.attach => axGeneratedObservation x y j.1) := by
  classical
  have htr := ax_trdeg_bound hAx D hconst n hn x y hy hdy hmod
  obtain ⟨T, hTsub, hTfinite, hTind, hTcard⟩ :=
    axGeneratedObservation_finite_basis x y n htr
  let obs := axGeneratedObservation x y
  have hTimage : T ⊆ obs '' (Finset.univ : Set (Fin n × Bool)) := by
    intro z hz
    obtain ⟨i, hi⟩ := hTsub hz
    exact ⟨i, Set.mem_univ _, hi⟩
  obtain ⟨J, hJuniv, hJcard, hJind⟩ :=
    lift_exact_finite_independent_values_to_labels
      (Finset.univ : Finset (Fin n × Bool)) obs T hTfinite hTimage
      hTind n hTcard
  exact ⟨J, hJcard, hJind⟩

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

end