import PreLean.Spine.Admission.PAHVRBRTransition

/-!
# Local rational rank around a single relation response

At stage N, retain only the products by odd value coordinates with index at
least K whose responses lie within ε of the original response. Under CX_BR,
every positive radius detects a nonzero response by infinite rational rank.
-/

noncomputable section

namespace Secondgen.Admission

open Filter

def brLocalResponseSpace (p : Poly) (N K : ℕ) (ε : ℝ) : Submodule ℚ ℂ :=
  Submodule.span ℚ {c : ℂ | ∃ k : ℕ, K ≤ k ∧ ‖c - ahvrBinomial p.vars p N‖ < ε ∧
    ahvrBinomial (MvPolynomial.X (k, 0) * p).vars (MvPolynomial.X (k, 0) * p) N = c}

/-- At any fixed stage, finite local rank forces the central response to vanish. -/
theorem CX_BR.finite_local_response_rank_iff (h : CX_BR) {p : Poly} (hp : Relation p)
    (N K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    FiniteDimensional ℚ (brLocalResponseSpace p N K ε) ↔ ahvrBinomial p.vars p N = 0 := by
  constructor
  · intro hfin
    by_contra hc
    obtain ⟨k, hk, _, hout, hclose⟩ :=
      h.cofinal_close_response hp hc (brLocalResponseSpace p N K ε) hfin K hε
    apply hout
    unfold brLocalResponseSpace
    exact Submodule.subset_span ⟨k, hk, hclose, rfl⟩
  · intro hz
    have hbot : brLocalResponseSpace p N K ε = ⊥ := by
      rw [brLocalResponseSpace, Submodule.span_eq_bot]
      rintro c ⟨k, _, _, hkc⟩
      rw [← hkc, ahvrBinomial_mul_vars _ p hp N, hz, mul_zero]
    rw [hbot]
    infer_instance

/-- For a transverse relation the stage threshold works for every starting
index and every positive radius simultaneously. -/
theorem CX_BR.eventually_infinite_local_response_rank (h : CX_BR) {p : Poly}
    (hp : Relation p) (hg : ∃ i ∈ p.vars, gradient p i ≠ 0) :
    ∀ᶠ N in atTop, ∀ K : ℕ, ∀ ε : ℝ, 0 < ε →
      ¬ FiniteDimensional ℚ (brLocalResponseSpace p N K ε) := by
  filter_upwards [(ahvrBinomial_norm_atTop p.vars p hg).eventually_gt_atTop 0] with N hN
  intro K ε hε hfin
  exact (norm_pos_iff.mp hN) ((h.finite_local_response_rank_iff hp N K hε).mp hfin)

/-- The stages may depend on the relation. The starting indices may grow
arbitrarily fast and the positive radii may shrink arbitrarily fast. -/
theorem CX_BR.algebraicIndependent_iff_local_response_rank (h : CX_BR)
    (K : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ N, 0 < ε N) :
    AlgebraicIndependent ℚ zetaJet ↔
      ∀ p : Poly, Relation p → ∃ᶠ N in atTop,
        FiniteDimensional ℚ (brLocalResponseSpace p N (K N) (ε N)) := by
  constructor
  · intro ha p hp
    apply Eventually.frequently
    filter_upwards with N
    apply (h.finite_local_response_rank_iff hp N (K N) (hε N)).mpr
    rw [relation_zero_of_independent ha hp]
    simp [ahvrBinomial, ahvrResponseSeq_eq, PFunctional]
  · intro hf
    by_contra hd
    obtain ⟨p, hp, _, _, ⟨i, hi⟩, hg⟩ := exists_minimal_transverse_relation hd
    apply hf p hp
    filter_upwards [h.eventually_infinite_local_response_rank hp ⟨i, hi, hg i hi⟩] with N hN
    exact hN (K N) (ε N) (hε N)

end Secondgen.Admission
