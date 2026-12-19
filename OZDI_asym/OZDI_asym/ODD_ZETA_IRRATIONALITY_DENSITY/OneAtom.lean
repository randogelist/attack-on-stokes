import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.AnchoredTransfer
import PreLean.Spine.Admission.PAHVRProductSupport
import PreLean.Spine.Admission.PAHVRBRDiagonalRow
import PreLean.Spine.Admission.PAHVRBRLimit
import PreLean.Spine.Admission.PAHVRBRRank

/-!
# A single Mangoldt coefficient for the affine odd-zeta problem

Index 1 in the secondgen convention is the integer 2. Every affine
exception has a nonzero coefficient at that same index. Under CX_BR,
products with fresh value coordinates then have infinite rational rank,
even arbitrarily close to that coefficient. This gives a criterion only.
Proving finite rank independently is still required.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open Filter MvPolynomial

/-- Every polynomial is read on its own support. -/
def atomTwo (p : Poly) : ℂ := mangoldtBeta p.vars p 1

private theorem affine_pairing (k : ℕ) (q : ℚ) (v : Index → ℂ) :
    PFunctional (affine k q).vars (affine k q) v =
      PFunctional (X (k, 0) : Poly).vars (X (k, 0)) v := by
  let I := (affine k q).vars ∪ (X (k, 0) : Poly).vars
  have h₁ : (affine k q).vars ⊆ I := Finset.subset_union_left
  have h₂ : (X (k, 0) : Poly).vars ⊆ I := Finset.subset_union_right
  rw [← PFunctional_eq_vars I _ h₁, ← PFunctional_eq_vars I _ h₂]
  simp only [PFunctional, gradient, affine, map_sub, pderiv_C, sub_zero]

theorem affine_atom (k : ℕ) (q : ℚ) (n : ℕ) :
    mangoldtBeta (affine k q).vars (affine k q) n =
      BRRow.rowAtom n * (point n : ℂ) ^ k := by
  have hb : beta (affine k q).vars (affine k q) n =
      beta (X (k, 0) : Poly).vars (X (k, 0)) n :=
    affine_pairing k q (fun i => ((GP.weight n * GP.feature i.1 i.2 n : ℝ) : ℂ))
  have he : mangoldtBeta (affine k q).vars (affine k q) n =
      mangoldtBeta (X (k, 0) : Poly).vars (X (k, 0)) n := by
    unfold mangoldtBeta
    rw [hb]
  rw [he, vars_X, BRRow.value_atom]

/-- The first surviving atom is log(2) / (8 * 4^k), independently of q. -/
theorem affine_first_atom (k : ℕ) (q : ℚ) :
    mangoldtBeta (affine k q).vars (affine k q) 0 = 0 ∧
    atomTwo (affine k q) = (Real.log 2 : ℂ) / 8 * (1 / 4 : ℂ) ^ k ∧
    atomTwo (affine k q) ≠ 0 := by
  have hΛ : ArithmeticFunction.vonMangoldt (1 + 1) = Real.log 2 := by
    simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have hw : (GP.weight 1 : ℂ) = 1 / 8 := by norm_num [GP.weight]
  have ht : (point 1 : ℂ) = 1 / 4 := by norm_num [point]
  have hl : (Real.log 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  refine ⟨by simp [mangoldtBeta, ArithmeticFunction.vonMangoldt_apply_one], ?_⟩
  rw [atomTwo, affine_atom, BRRow.rowAtom, hΛ, hw, ht, ← div_eq_mul_one_div]
  exact ⟨rfl, mul_ne_zero (div_ne_zero hl (by norm_num)) (pow_ne_zero _ (by norm_num))⟩

theorem atomTwo_product {k : ℕ} {q : ℚ} (hp : Relation (affine k q)) (j : ℕ) :
    atomTwo (X (j, 0) * affine k q) = Z j * atomTwo (affine k q) := by
  unfold atomTwo
  rw [mangoldtBeta_mul_vars _ _ hp]
  simp only [evalP, aeval_X, Z]

/-- One fixed exception supplies products escaping every prescribed finite
rational subspace, even with arbitrarily late multipliers and small radius. -/
theorem atomTwo_escape (hBR : CX_BR) {k : ℕ} {q : ℚ} (hp : Relation (affine k q))
    (W : Submodule ℚ ℂ) (hW : FiniteDimensional ℚ W) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j : ℕ, K ≤ j ∧ k < j ∧ Relation (X (j, 0) * affine k q) ∧
      atomTwo (X (j, 0) * affine k q) ∉ W ∧
      ‖atomTwo (X (j, 0) * affine k q) - atomTwo (affine k q)‖ < ε := by
  let c := atomTwo (affine k q)
  have hc : c ≠ 0 := (affine_first_atom k q).2.2
  have ht := oddZeta_value_limit.mul_const c
  rw [one_mul] at ht
  obtain ⟨B, hB⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε hε)
  let _ : FiniteDimensional ℚ W := hW
  obtain ⟨j, hj, hout⟩ := hBR.cofinal_escape (W.map (LinearMap.mulRight ℚ c⁻¹))
    (by infer_instance) (max (max K (k + 1)) B)
  have hnew := (le_max_left _ _).trans hj
  refine ⟨j, (le_max_left _ _).trans hnew, (le_max_right _ _).trans hnew, ?_, ?_, ?_⟩
  · rw [relation_iff_eval_eq_zero, map_mul, (relation_iff_eval_eq_zero _).mp hp, mul_zero]
  · rw [atomTwo_product hp]
    intro hm
    apply hout
    refine Submodule.mem_map.mpr ⟨_, hm, ?_⟩
    exact mul_inv_cancel_right₀ hc _
  · rw [atomTwo_product hp]
    simpa only [dist_eq_norm, Z, c] using hB j ((le_max_right _ _).trans hj)

/-- Only products from this one affine polynomial, restricted to a neighborhood
of its coefficient at integer 2. -/
def localAtomTwoSpace (k : ℕ) (q : ℚ) (K : ℕ) (ε : ℝ) : Submodule ℚ ℂ :=
  Submodule.span ℚ {z : ℂ | ∃ j : ℕ, K ≤ j ∧ k < j ∧
    ‖z - atomTwo (affine k q)‖ < ε ∧ atomTwo (X (j, 0) * affine k q) = z}

theorem infinite_local_atomTwo_rank (hBR : CX_BR) {k : ℕ} {q : ℚ}
    (hp : Relation (affine k q)) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ¬ FiniteDimensional ℚ (localAtomTwoSpace k q K ε) := by
  intro hfin
  obtain ⟨j, hj, hkj, _, hout, hclose⟩ :=
    atomTwo_escape hBR hp (localAtomTwoSpace k q K ε) hfin K hε
  apply hout
  unfold localAtomTwoSpace
  exact Submodule.subset_span ⟨j, hj, hkj, hclose, rfl⟩

/-- Only affine relations and degree-one fresh multipliers enter this space. -/
def atomTwoSpace (K : ℕ) : Submodule ℚ ℂ :=
  Submodule.span ℚ {z : ℂ | ∃ (k : ℕ) (q : ℚ) (j : ℕ), Relation (affine k q) ∧
    K ≤ j ∧ k < j ∧ atomTwo (X (j, 0) * affine k q) = z}

/-- Any single multiplier cutoff works. No averaging over atoms or stages. -/
theorem all_outsideQ_iff_finite_atomTwo_rank (hBR : CX_BR) (K : ℕ) :
    (∀ k : ℕ, OutsideQ (Z k)) ↔ FiniteDimensional ℚ (atomTwoSpace K) := by
  constructor
  · intro hall
    have hbot : atomTwoSpace K = ⊥ := by
      rw [atomTwoSpace, Submodule.span_eq_bot]
      rintro _ ⟨k, q, _, hp, _, _, _⟩
      exact (hall k q ((affine_relation k q).mp hp)).elim
    rw [hbot]
    infer_instance
  · intro hfin k q he
    have hp := (affine_relation k q).mpr he
    obtain ⟨j, hj, hkj, _, hout, _⟩ :=
      atomTwo_escape hBR hp (atomTwoSpace K) hfin K (show (0 : ℝ) < 1 by norm_num)
    apply hout
    unfold atomTwoSpace
    exact Submodule.subset_span ⟨k, q, j, hp, hj, hkj, rfl⟩

#print axioms affine_first_atom
#print axioms atomTwo_escape
#print axioms infinite_local_atomTwo_rank
#print axioms all_outsideQ_iff_finite_atomTwo_rank

end Secondgen.Admission.Anchored

end
