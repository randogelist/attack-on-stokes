import PreLean.Spine.Admission.PAHVRBRPreservation
import PreLean.Spine.Admission.PAHVRBRLimit
import PreLean.Spine.Admission.PAHVRBRResponseRank

/-!
# Cofinal multiplication of relations

For the special multiplier X_(k,0), the response approaches its original
value. The correction at scale 4^k has leading coefficient 1/8. At any
fixed stage with a nonzero response, the new responses still escape
every finite-dimensional rational subspace arbitrarily close to that value.
-/

namespace Secondgen.Admission

open Filter Secondgen.Foundations
open scoped Topology

/-- Under CX_BR the multiplier is nonvanishing for all permitted offsets
at the same arbitrarily late index. Stage thresholds are per polynomial. -/
theorem CX_BR.cofinal_product_preservation (h : CX_BR) (I : Finset Index) (d : ℕ) :
    ∃ᶠ k : ℕ in atTop, (∀ i ∈ I, i.1 < k) ∧ Irrational (zetaJet (k, 0)).re ∧
      ∀ a : ℚ, a ≠ 0 → ∀ q : Poly, q.vars ⊆ I → q.totalDegree ≤ d →
        let A := brExtension k a q
        evalP A ≠ 0 ∧ ∀ p : Poly, (Relation (A * p) ↔ Relation p) ∧
          (∀ᶠ N in atTop, (AHVRBinomialTest ahvrExplicitInput (A * p) N ↔
            AHVRBinomialTest ahvrExplicitInput p N)) ∧
          (Relation p → (HasSubexponentialGrowth (fun N => ‖ahvrBinomial (A * p).vars (A * p) N‖) ↔
            HasSubexponentialGrowth (fun N => ‖ahvrBinomial p.vars p N‖))) := by
  refine frequently_atTop.mpr ?_
  intro K
  obtain ⟨k, hk, hnew, hirr, hall⟩ := h.cofinal_bounded_degree I d K
  refine ⟨k, hk, hnew, hirr, ?_⟩
  intro a ha q hq hd
  let A := brExtension k a q
  have hA : evalP A ≠ 0 := fun he => hall a ha q hq hd ((relation_iff_eval_eq_zero A).mpr he)
  exact ⟨hA, fun p => ⟨relation_mul_iff_of_eval_ne A p hA,
    ahvrBinomialTest_mul_eventually A p hA, ahvrBinomial_mul_subexponential_iff A p hA⟩⟩

/-- The first correction acts on the original all-integer transform. -/
theorem pTransform_oddZeta_scaled_limit (p : Poly) (hp : Relation p)
    (z : ℂ) (hz : ‖z‖ < 1) :
    Tendsto (fun k : ℕ => (4 : ℂ) ^ k *
      (A6.atomicTransform (pAtoms (MvPolynomial.X (k, 0) * p).vars (MvPolynomial.X (k, 0) * p)) z -
        A6.atomicTransform (pAtoms p.vars p) z))
      atTop (𝓝 ((1 / 8 : ℂ) * A6.atomicTransform (pAtoms p.vars p) z)) := by
  simp only [pTransform_eq_pairing _ _ z hz]
  exact PFunctional_oddZeta_scaled_limit p hp (pTransformJet z)

/-- The same correction applies to every fixed binomial stage. -/
theorem ahvrBinomial_oddZeta_scaled_limit (p : Poly) (hp : Relation p) (N : ℕ) :
    Tendsto (fun k : ℕ => (4 : ℂ) ^ k *
      (ahvrBinomial (MvPolynomial.X (k, 0) * p).vars (MvPolynomial.X (k, 0) * p) N -
        ahvrBinomial p.vars p N)) atTop (𝓝 ((1 / 8 : ℂ) * ahvrBinomial p.vars p N)) := by
  refine (oddZeta_scaled_limit.mul_const (ahvrBinomial p.vars p N)).congr' ?_
  filter_upwards with k
  rw [ahvrBinomial_mul_vars _ p hp N, mul_assoc, sub_mul, one_mul]
  simp only [evalP, MvPolynomial.aeval_X]

/-- At fixed N the actual product responses can escape W arbitrarily
close to the old response, with the new index beyond any prescribed K. -/
theorem CX_BR.cofinal_close_response (h : CX_BR) {N : ℕ} {p : Poly} (hp : Relation p)
    (hc : ahvrBinomial p.vars p N ≠ 0) (W : Submodule ℚ ℂ)
    (hW : FiniteDimensional ℚ W) (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, K ≤ k ∧
      let q := MvPolynomial.X (k, 0) * p
      Relation q ∧ ahvrBinomial q.vars q N ∉ W ∧
        ‖ahvrBinomial q.vars q N - ahvrBinomial p.vars p N‖ < ε := by
  have ht := oddZeta_value_limit.mul_const (ahvrBinomial p.vars p N)
  rw [one_mul] at ht
  obtain ⟨B, hB⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht ε hε)
  obtain ⟨k, hk, _, hout⟩ := h.cofinal_response_escape hp hc W hW (max K B)
  refine ⟨k, (le_max_left _ _).trans hk, ?_, ?_, ?_⟩
  · rw [relation_iff_eval_eq_zero, map_mul, (relation_iff_eval_eq_zero p).mp hp, mul_zero]
  · rw [ahvrBinomial_mul_vars _ p hp N]
    simpa only [evalP, MvPolynomial.aeval_X] using hout
  · rw [ahvrBinomial_mul_vars _ p hp N]
    simpa only [dist_eq_norm, evalP, MvPolynomial.aeval_X] using
      hB k ((le_max_right _ _).trans hk)

end Secondgen.Admission
