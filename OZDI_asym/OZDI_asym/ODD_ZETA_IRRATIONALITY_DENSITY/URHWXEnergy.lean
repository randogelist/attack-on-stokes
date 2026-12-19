import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHLogAverage
import LanglandsAssembly.GrandRHNativeCircle
import LanglandsAssembly.GrandRHNativeAnalyticClosure
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# A logarithmic criterion for the finite prime–Laguerre bound

For a nonnegative series, the partial sums diverge to infinity whenever
the series fails to converge. Hence a fixed upper bound on logarithmic
averages of the partial sums along an unbounded set forces convergence.
The bound and the set of prefix lengths may depend on the object and
the reciprocal radius. The arithmetic estimate remains an input.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHAxiomTransport
open LanglandsAssembly.GrandRHNativeCircle LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology

/-- The inner sum includes index zero. The outer average uses positive indices. -/
theorem summable_iff_log_prefix {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) :
    Summable u ↔ ∃ C : ℝ, ∃ᶠ n in atTop,
      logAverage (fun j => ∑ k ∈ Finset.range j, u k) n ≤ C := by
  constructor
  · intro hs
    let L := ∑' k, u k
    have ht : Tendsto (logAverage (fun j => ∑ k ∈ Finset.range j, u k)) atTop (𝓝 L) :=
      logAverage_tendsto hs.hasSum.tendsto_sum_nat
    have he : ∀ᶠ n in atTop, logAverage (fun j => ∑ k ∈ Finset.range j, u k) n < L + 1 :=
      ht.eventually (Iio_mem_nhds (lt_add_of_pos_right L zero_lt_one))
    exact ⟨L + 1, (he.mono fun _ hn => hn.le).frequently⟩
  · rintro ⟨C, hC⟩
    refine (summable_iff_not_tendsto_nat_atTop_of_nonneg hu).mpr fun hd => ?_
    have he := logAverage_eventually_gt (hd.eventually_ge_atTop (C + 1))
      (lt_add_of_pos_right C zero_lt_one)
    obtain ⟨n, hn, hgt⟩ := (hC.and_eventually he).exists
    exact hn.not_gt hgt

/-- Logarithmic averages of cumulative weighted square sums at each reciprocal radius. -/
def LogEnergy (c : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, 1 < b → ∃ C : ℝ, ∃ᶠ n in atTop,
    logAverage (fun j => ∑ k ∈ Finset.range j, ‖weightedCoefficient c b k‖ ^ 2) n ≤ C

theorem weightedL2_iff_logEnergy (c : ℕ → ℂ) :
    WeightedL2 c ↔ LogEnergy c := by
  have h (b : ℝ) := summable_iff_log_prefix
    (u := fun k => ‖weightedCoefficient c b k‖ ^ 2) (fun _ => sq_nonneg _)
  exact ⟨fun hs b hb => (h b).mp (hs b hb), fun he b hb => (h b).mpr (he b hb)⟩

theorem finiteArithmeticBound_iff_logEnergy (A : AutomorphicData) :
    FiniteArithmeticBound A ↔ ∀ D, LogEnergy (finitePrimeLaguerre A D) := by
  unfold FiniteArithmeticBound
  refine forall_congr' fun D => ?_
  exact (weightedL2_iff_subexponential (finitePrimeLaguerre A D)).symm.trans
    (weightedL2_iff_logEnergy (finitePrimeLaguerre A D))

/-- Right-half strip exclusion needs the prime identity, absolute prime moment
and continuation supplied by P. Reflection is unnecessary for this direction. -/
theorem rightZeroFree_of_logEnergy (A : AutomorphicData)
    (P : PrimeCayleyContinuationInputs A)
    (h : ∀ D, LogEnergy (finitePrimeLaguerre A D)) : RightZeroFree A :=
  rightZeroFree_of_finiteArithmeticBound A P.exponentialTail P.taylorObstruction
    ((finiteArithmeticBound_iff_logEnergy A).mpr h)

#print axioms summable_iff_log_prefix
#print axioms weightedL2_iff_logEnergy
#print axioms finiteArithmeticBound_iff_logEnergy
#print axioms rightZeroFree_of_logEnergy

end Secondgen.Admission.OddURH

end
