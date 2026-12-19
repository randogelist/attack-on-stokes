import PreLean.Spine.Admission.PAHVRBRRank
import PreLean.Spine.Admission.PAHVRBRSpan
import PreLean.Spine.Admission.PAHVRBinomialTest

/-!
# Cofinal tests from the rational rank of the odd values

The old coordinates may include derivatives of arbitrary orders. Their
support and degree bound are fixed before the new value is selected.
The stage at which the inequality starts to hold may depend on the polynomial.
-/

noncomputable section

namespace Secondgen.Admission

open Filter MvPolynomial
open scoped Topology

/-- Adjoin a fresh value coordinate linearly to a polynomial on the old jets. -/
def brExtension (k : ℕ) (a : ℚ) (q : Poly) : Poly :=
  C a * X (k, 0) + q

theorem brExtension_nonrelation {k : ℕ} {a : ℚ} {q : Poly} {W : Submodule ℚ ℂ}
    (hk : zetaJet (k, 0) ∉ W) (ha : a ≠ 0) (hq : evalP q ∈ W) :
    ¬ Relation (brExtension k a q) := by
  intro hr
  have he := (relation_iff_eval_eq_zero _).mp hr
  rw [brExtension, map_add, map_mul, evalP, aeval_C, aeval_X, ← Algebra.smul_def] at he
  apply hk
  apply (W.smul_mem_iff ha).mp
  rw [eq_neg_of_add_eq_zero_left he]
  exact W.neg_mem hq

/-- One irrational odd value escapes every polynomial of the specified
degree on I, with any nonzero rational coefficient on the new variable. -/
theorem CX_BR.cofinal_bounded_degree (h : CX_BR) (I : Finset Index) (d K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ (∀ i ∈ I, i.1 < k) ∧ Irrational (zetaJet (k, 0)).re ∧
      ∀ a : ℚ, a ≠ 0 → ∀ q : Poly, q.vars ⊆ I → q.totalDegree ≤ d →
        ¬ Relation (brExtension k a q) := by
  obtain ⟨W, hW, hmem⟩ := exists_jet_polynomial_span I d
  have h1 : (1 : ℂ) ∈ W := by
    have hc := hmem (C 1) (by simp [vars_C]) (by simp [totalDegree_C])
    simpa only [C_1, map_one] using hc
  obtain ⟨k, hk, hne⟩ := h.cofinal_escape W hW (max K (I.sup Prod.fst + 1))
  have hnew (i : Index) (hi : i ∈ I) : i.1 < k := by
    have hle : i.1 ≤ I.sup Prod.fst := Finset.le_sup (f := Prod.fst) hi
    exact lt_of_le_of_lt hle (Nat.lt_of_succ_le ((le_max_right _ _).trans hk))
  refine ⟨k, (le_max_left _ _).trans hk, hnew, zetaJet_irrational_of_notMem h1 hne, ?_⟩
  intro a ha q hq hd
  exact brExtension_nonrelation hne ha (hmem q hq hd)

/-- Any sufficiently accurate sequence of inputs works. The value index
is chosen once, before the coefficients and the approximation stage. -/
theorem CX_BR.cofinal_binomial_test (h : CX_BR) (I : Finset Index) (d K : ℕ)
    {Y : ℕ → Index → ℂ}
    (hY : ∀ i, Tendsto (fun N : ℕ => (2 : ℝ) ^ N * ‖Y N i - zetaJet i‖) atTop (𝓝 0)) :
    ∃ k : ℕ, K ≤ k ∧ (∀ i ∈ I, i.1 < k) ∧ Irrational (zetaJet (k, 0)).re ∧
      ∀ a : ℚ, a ≠ 0 → ∀ q : Poly, q.vars ⊆ I → q.totalDegree ≤ d →
        ∀ᶠ N in atTop, AHVRBinomialTest Y (brExtension k a q) N := by
  obtain ⟨k, hk, hnew, hirr, hall⟩ := h.cofinal_bounded_degree I d K
  refine ⟨k, hk, hnew, hirr, ?_⟩
  intro a ha q hq hd
  exact ahvrBinomialTest_of_nonrelation hY _ (hall a ha q hq hd)

end Secondgen.Admission
