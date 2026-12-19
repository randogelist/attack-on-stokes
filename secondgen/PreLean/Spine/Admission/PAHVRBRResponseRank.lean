import PreLean.Spine.Admission.PAHVRBRRank
import PreLean.Spine.Admission.PAHVRProductSupport
import PreLean.Spine.Admission.PAHVRBinomialTest
import PreLean.Spine.Admission.PAHVRRelation

/-!
# Rational rank of binomial responses at a common stage

Multiplying a relation by a coordinate variable multiplies its response
by the corresponding jet at the same stage. Under the Ball–Rivoal rank
hypothesis a single nonzero response therefore forces infinite rational
dimension. A minimal nonzero relation supplies such a response eventually.
-/

noncomputable section

namespace Secondgen.Admission

open Filter

/-- Every polynomial is tested on its own variables, at the same stage N. -/
def brResponseSpace (N : ℕ) : Submodule ℚ ℂ :=
  Submodule.span ℚ {c : ℂ | ∃ p : Poly, Relation p ∧ ahvrBinomial p.vars p N = c}

theorem brResponseSpace_eq_bot_iff (N : ℕ) :
    brResponseSpace N = ⊥ ↔ ∀ p : Poly, Relation p → ahvrBinomial p.vars p N = 0 := by
  rw [brResponseSpace, Submodule.span_eq_bot]
  constructor
  · exact fun hz p hp => hz _ ⟨p, hp, rfl⟩
  · rintro hz _ ⟨p, hp, rfl⟩
    exact hz p hp

theorem brResponseSpace_mul_mem (N : ℕ) (A p : Poly) (hp : Relation p) :
    evalP A * ahvrBinomial p.vars p N ∈ brResponseSpace N := by
  have hap : Relation (A * p) := by
    rw [relation_iff_eval_eq_zero, map_mul, (relation_iff_eval_eq_zero p).mp hp, mul_zero]
  unfold brResponseSpace
  exact Submodule.subset_span ⟨A * p, hap, ahvrBinomial_mul_vars A p hp N⟩

/-- Arbitrarily late odd coordinates produce responses outside any prescribed
finite-dimensional rational subspace, without changing the stage. -/
theorem CX_BR.cofinal_response_escape (h : CX_BR) {N : ℕ} {p : Poly} (hp : Relation p)
    (hc : ahvrBinomial p.vars p N ≠ 0) (W : Submodule ℚ ℂ)
    (hW : FiniteDimensional ℚ W) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ zetaJet (k, 0) * ahvrBinomial p.vars p N ∈ brResponseSpace N ∧
      zetaJet (k, 0) * ahvrBinomial p.vars p N ∉ W := by
  let c := ahvrBinomial p.vars p N
  let _ : FiniteDimensional ℚ W := hW
  obtain ⟨k, hk, hout⟩ := h.cofinal_escape (W.map (LinearMap.mulRight ℚ c⁻¹))
    (by infer_instance) K
  refine ⟨k, hk, ?_, ?_⟩
  · simpa only [evalP, MvPolynomial.aeval_X] using
      brResponseSpace_mul_mem N (MvPolynomial.X (k, 0)) p hp
  · intro hm
    apply hout
    refine Submodule.mem_map.mpr ⟨_, hm, ?_⟩
    exact mul_inv_cancel_right₀ hc _

/-- Finite rank at one stage is equivalent to simultaneous vanishing there. -/
theorem CX_BR.finite_response_rank_iff (h : CX_BR) (N : ℕ) :
    FiniteDimensional ℚ (brResponseSpace N) ↔
      ∀ p : Poly, Relation p → ahvrBinomial p.vars p N = 0 := by
  constructor
  · intro hfin p hp
    by_contra hc
    obtain ⟨_, _, hin, hout⟩ := h.cofinal_response_escape hp hc (brResponseSpace N) hfin 0
    exact hout hin
  · intro hz
    rw [(brResponseSpace_eq_bot_iff N).mpr hz]
    infer_instance

theorem CX_BR.eventually_infinite_response_rank (h : CX_BR)
    (hd : ¬ AlgebraicIndependent ℚ zetaJet) :
    ∀ᶠ N in atTop, ¬ FiniteDimensional ℚ (brResponseSpace N) := by
  obtain ⟨p, hp, _, _, ⟨i, hi⟩, hg⟩ := exists_minimal_transverse_relation hd
  have ht := ahvrBinomial_norm_atTop p.vars p ⟨i, hi, hg i hi⟩
  filter_upwards [ht.eventually_gt_atTop 0] with N hN
  intro hfin
  exact (norm_pos_iff.mp hN) ((h.finite_response_rank_iff N).mp hfin p hp)

/-- The stages must be common to all relations. The rank bound may vary with N. -/
theorem CX_BR.algebraicIndependent_iff_finite_response_rank (h : CX_BR) :
    AlgebraicIndependent ℚ zetaJet ↔
      ∃ᶠ N in atTop, FiniteDimensional ℚ (brResponseSpace N) := by
  constructor
  · intro ha
    apply Eventually.frequently
    filter_upwards with N
    apply (h.finite_response_rank_iff N).mpr
    intro p hp
    rw [relation_zero_of_independent ha hp]
    simp [ahvrBinomial, ahvrResponseSeq_eq, PFunctional]
  · intro hf
    by_contra hd
    exact hf (h.eventually_infinite_response_rank hd)

end Secondgen.Admission
