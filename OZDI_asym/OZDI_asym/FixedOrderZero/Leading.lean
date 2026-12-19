import OZDI_asym.FixedOrderZero.Decay
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Monoid

/-!
# Polynomial dependence on the translation parameter

For each nonzero coefficient polynomial, take the leading Dirichlet
index from OZDI_asym. Choose the smallest index, breaking ties by the
largest power of the translation parameter. The resulting term is
asymptotically larger in modulus than every other term.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.FixedOrderZero

open Filter
open scoped Topology

def specialize (Q : Polynomial Test) (r : ℕ) : ℂ :=
  Polynomial.eval₂ (MvPolynomial.aeval (shiftedJet r) : Test →ₐ[ℂ] ℂ).toRingHom
    (r : ℂ) Q

private theorem peak (S : Finset ℕ) (hne : S.Nonempty) (k : ℕ → ℕ) :
    ∃ d ∈ S, ∀ j ∈ S, j ≠ d → k d < k j ∨ (k d = k j ∧ j < d) := by
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image k hne
  let T := S.filter fun j => k j = k i
  have ht : T.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
  let d := T.max' ht
  obtain ⟨hd, hkd⟩ := Finset.mem_filter.mp (T.max'_mem ht)
  refine ⟨d, hd, ?_⟩
  intro j hj hne'
  rw [show k d = k i from hkd]
  rcases (hmin j hj).lt_or_eq with h | h
  · exact Or.inl h
  · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hj, h.symm⟩
    exact Or.inr ⟨h, lt_of_le_of_ne (T.le_max' j hjT) hne'⟩

private theorem weighted_limit (v : ℕ → ℂ) (c : ℂ) (k l j d : ℕ)
    (hv : Tendsto (fun r : ℕ => v r / (point l : ℂ) ^ r) atTop (𝓝 c))
    (h : k < l ∨ (k = l ∧ j < d)) :
    Tendsto (fun r : ℕ => (v r * (r : ℂ) ^ j) /
      ((point k : ℂ) ^ r * (r : ℂ) ^ d)) atTop (𝓝 0) := by
  have ht := hv.mul (smaller_scale k l j d h)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards with r
  have hp : (point l : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (show 0 < point l by unfold point; positivity).ne'
  change v r / (point l : ℂ) ^ r *
    (((point l : ℂ) ^ r * (r : ℂ) ^ j) / ((point k : ℂ) ^ r * (r : ℂ) ^ d)) = _
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hp)]

/-- The nonzero asymptotic constant also excludes infinitely many zeros.
The underlying test may use jets of different orders. -/
theorem polynomial_leading {Q : Polynomial Test} (hQ : Q ≠ 0) :
    ∃ k d : ℕ, ∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun r : ℕ =>
      specialize Q r / ((point k : ℂ) ^ r * (r : ℂ) ^ d)) atTop (𝓝 c) := by
  classical
  have H (j : ℕ) : ∃ k : ℕ, j ∈ Q.support →
      coefficients (Q.coeff j) (k + 1) ≠ 0 ∧
      Tendsto (fun r : ℕ => value (Q.coeff j) r / (point k : ℂ) ^ r)
        atTop (𝓝 (coefficients (Q.coeff j) (k + 1))) := by
    by_cases hj : j ∈ Q.support
    · obtain ⟨k, _, hne, ht⟩ := leading (Polynomial.mem_support_iff.mp hj)
      exact ⟨k, fun _ => ⟨hne, ht⟩⟩
    · exact ⟨0, fun h => (hj h).elim⟩
  choose k hk using H
  obtain ⟨d, hd, hpeak⟩ := peak Q.support (Polynomial.support_nonempty.mpr hQ) k
  let c := coefficients (Q.coeff d) (k d + 1)
  let f (j r : ℕ) := (value (Q.coeff j) r * (r : ℂ) ^ j) /
    ((point (k d) : ℂ) ^ r * (r : ℂ) ^ d)
  have ht (j : ℕ) (hj : j ∈ Q.support) :
      Tendsto (f j) atTop (𝓝 (if j = d then c else 0)) := by
    by_cases he : j = d
    · subst j
      rw [if_pos rfl]
      refine (hk d hd).2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with r hr
      have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
      unfold f
      rw [mul_div_mul_right _ _ (pow_ne_zero _ hr')]
    · rw [if_neg he]
      exact weighted_limit _ _ _ _ _ _ (hk j hj).2 (hpeak j hj he)
  have hsum := tendsto_finsetSum (f := f) (a := fun j => if j = d then c else 0)
    Q.support ht
  rw [Finset.sum_ite_eq', if_pos hd] at hsum
  refine ⟨k d, d, c, (hk d hd).1, hsum.congr' ?_⟩
  filter_upwards with r
  simp only [specialize, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_div]
  <;> rfl

theorem specialize_eventually_ne {Q : Polynomial Test} (hQ : Q ≠ 0) :
    ∀ᶠ r : ℕ in atTop, specialize Q r ≠ 0 := by
  obtain ⟨k, d, c, hc, ht⟩ := polynomial_leading hQ
  filter_upwards [ht.norm.eventually (lt_mem_nhds (norm_pos_iff.mpr hc))] with r hr
  intro he
  change 0 < ‖specialize Q r / ((point k : ℂ) ^ r * (r : ℂ) ^ d)‖ at hr
  rw [he, zero_div, norm_zero] at hr
  exact lt_irrefl _ hr

end Secondgen.Admission.OZDIAsym.FixedOrderZero

end
