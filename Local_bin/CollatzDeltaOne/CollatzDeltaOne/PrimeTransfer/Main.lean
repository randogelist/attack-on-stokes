import CollatzDeltaOne.PrimeTransfer.Pairs
import CollatzDeltaOne.PrimeTransfer.Sieve
import CollatzDeltaOne.PrimeTransfer.Moments
import CollatzDeltaOne.Positive.Trimmed.Optimized

/-!
Prime transfer, Revision 4 follow-up. The density and its positivity are
imported theorems. All further analytic estimates are explicit hypotheses.
In particular no small-disagreement subsequence is supplied.
-/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer

open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Late rough squarefree integers in the dyadic shell, before imposing
the three-factor cutoff. The power inequality encodes p ≥ X^(4/25). -/
def lateRough (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (2^m) (2*2^m)).filter fun n =>
    Squarefree n ∧ late n = 1 ∧ ∀ p ∈ n.primeFactors, (2^m)^4 ≤ p^25

theorem lateRough_shell : Sieve.Shell lateRough := by
  apply Eventually.of_forall
  intro m n hn
  unfold lateRough at hn
  obtain ⟨hi, hs, _⟩ := Finset.mem_filter.mp hn
  have hh : n ≤ 2*2^m := (Finset.mem_Ico.mp hi).2.le
  refine ⟨hs, ?_⟩
  unfold Sieve.X
  exact_mod_cast hh

/-- The optimized positivity theorem rules out the spurious root b = 1. -/
theorem density :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨hpos, δ, hlow, hle, ht⟩ := Positive.Trimmed.Optimized.main
  exact ⟨δ, hpos.trans_le hlow, hle, ht⟩

def DensityOne : Prop := Tendsto share atTop (𝓝 1)

theorem densityOne_iff {δ : ℝ} (ht : Tendsto share atTop (𝓝 δ)) :
    DensityOne ↔ 1 - δ = 0 := by
  constructor
  · intro h
    exact sub_eq_zero.mpr (tendsto_nhds_unique (show Tendsto share atTop (𝓝 1) from h) ht)
  · intro h
    rw [← sub_eq_zero.mp h] at ht
    exact ht

/-- The sieve sample is fixed by the ordinary clock. Only the three estimates
in Sieve.Estimates are needed in this statement. -/
theorem three_factor_criterion
    (input : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Tendsto share atTop (𝓝 δ) →
      Sieve.Estimates lateRough (1-δ)) :
    DensityOne ↔ liminf (Sieve.V lateRough) atTop = 0 := by
  obtain ⟨δ, hp, hu, ht⟩ := density
  exact (densityOne_iff ht).trans (Sieve.zero_iff (sub_nonneg.mpr hu)
    lateRough_shell (input δ hp hu ht)).symm

/-- The forward implication from small reference disagreement needs no
estimate on the density of late single primes. -/
theorem density_of_small_reference {P Q : Lists} (hne : Populated P Q)
    (transfer : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Tendsto share atTop (𝓝 δ) →
      Transfer P Q (1-δ)) (small : SmallAlong (refError P Q)) : DensityOne := by
  obtain ⟨δ, hp, hu, ht⟩ := density
  exact (densityOne_iff ht).mpr (deficit_zero_of_ref (sub_nonneg.mpr hu)
    (by linarith) hne (transfer δ hp hu ht) small)

/-- Both tests for the actual prime-root intervals of (P37). -/
theorem main (hne : Populated smallRoots largeRoots)
    (input : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → Tendsto share atTop (𝓝 δ) →
      Transfer smallRoots largeRoots (1-δ) ∧ PrimeUpper largeRoots (1-δ)) :
    (DensityOne ↔ SmallAlong (pairError smallRoots largeRoots)) ∧
    (DensityOne ↔ SmallAlong (refError smallRoots largeRoots)) := by
  obtain ⟨δ, hp, hu, ht⟩ := density
  obtain ⟨h, he⟩ := input δ hp hu ht
  have hb : 0 ≤ 1-δ := sub_nonneg.mpr hu
  have hb' : 1-δ < 1 := by linarith only [hp]
  exact ⟨(densityOne_iff ht).trans (pair_criterion hb hb' hne h).symm,
    (densityOne_iff ht).trans (ref_criterion hb hb' hne h he).symm⟩

#print axioms density
#print axioms pair_formula
#print axioms pair_limit
#print axioms density_of_small_reference
#print axioms three_factor_criterion
#print axioms CollatzDeltaOne.PrimeTransfer.main

end CollatzDeltaOne.PrimeTransfer
end
