import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHAtom
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHLog
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPairs

/-!
# Only correlations of distinct integers remain

The part of the normalized square from equal indices is harmonic,
uniformly in the character. It can be removed entirely from the
subpower hypothesis. Only an upper estimate on the signed sum remains.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

omit [NeZero q] in
theorem selfTerm_nonneg (k : ℕ) : 0 ≤ selfTerm χ k :=
  div_nonneg (tsum_nonneg fun _ => sq_nonneg _) (Real.sqrt_nonneg _)

theorem selfTerm_bound (k : ℕ) : selfTerm χ k ≤ 36 / ((k:ℝ)+1) := by
  let x := (k:ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have ht : Summable (weightedTwist χ k) := (twisted_average χ k).summable
  have hh : (∑' n, ‖weightedTwist χ k n‖ ^ 2) ≤ 36 / Real.sqrt x := by
    have hu := (probability_total k).mul_left (36 / Real.sqrt x)
    rw [mul_one] at hu
    refine hasSum_le ?_ (square_summable ht).hasSum hu
    intro n
    rw [pow_two]
    have hn := weightedTwist_le χ k n
    exact mul_le_mul (hn.trans (probability_max k n)) hn (norm_nonneg _) (by positivity)
  unfold selfTerm
  refine (div_le_div_of_nonneg_right hh (Real.sqrt_nonneg _)).trans_eq ?_
  change 36 / Real.sqrt x / Real.sqrt x = 36 / x
  rw [div_div, ← pow_two, Real.sq_sqrt hx.le]

theorem selfTerm_dyadic (n : ℕ) :
    (∑ k ∈ Finset.range (2^n), selfTerm χ k) ≤ 36 * ((n:ℝ)+1) :=
  harmonic_dyadic (selfTerm_bound χ) n

def CrossBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    (∑ k ∈ Finset.range (2^n), crossTerm χ k) ≤ C * ((2:ℝ)^n)^ε

theorem cross_iff : CrossBound χ ↔ Cancellation (delta (samples χ.LFunction)) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC, hc⟩ := h ε hε
    obtain ⟨D, hD, hd⟩ := harmonic_subpower (selfTerm_bound χ) ε hε
    refine ⟨C+D, add_nonneg hC hD, ?_⟩
    intro n
    rw [add_mul]
    refine le_trans ?_ (add_le_add (hc n) (hd n))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    rw [crossTerm_eq, sub_add_cancel]
  · intro h ε hε
    obtain ⟨C, hC, hc⟩ := h ε hε
    refine ⟨C, hC, fun n => le_trans ?_ (hc n)⟩
    apply Finset.sum_le_sum
    intro k _
    rw [crossTerm_eq]
    exact sub_le_self _ (selfTerm_nonneg χ k)

theorem primitive_grh_of_cross
    (h : ∀ (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N),
      ψ.IsPrimitive → CrossBound ψ) :
    ∀ (N : ℕ) [NeZero N] (ψ : DirichletCharacter ℂ N),
      ψ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        ψ.LFunction s = 0 → s.re = (1:ℝ)/2 :=
  primitive_grh_of_cancellation fun N _ ψ hp => (cross_iff ψ).mp (h N ψ hp)

#print axioms probability_max
#print axioms distinctPair_sum
#print axioms crossTerm_eq
#print axioms selfTerm_bound
#print axioms selfTerm_dyadic
#print axioms cross_iff
#print axioms primitive_grh_of_cross
#print axioms universal_of_cancellation
#print axioms rh_of_diagonal_energy

end Secondgen.Admission.OddURH

end
