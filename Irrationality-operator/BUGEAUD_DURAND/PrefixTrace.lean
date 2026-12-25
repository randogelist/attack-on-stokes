import BUGEAUD_DURAND.TraceRemainder

/-! A common exact character trace for global shells and prefix shells.
The low-frequency coefficient is shared; all prefix-specific variance
is represented by the same nonzero character remainder. -/
namespace BugeaudDurand.PrefixTrace

open scoped BigOperators ArithmeticFunction.Moebius
open BugeaudDurand.Prefix BugeaudDurand.UpperShell BugeaudDurand.CyclicCharacter
open BugeaudDurand.ShellMobius BugeaudDurand.TraceRemainder

noncomputable section

def shellZero (K : Type*) [Field K] (Q c : ℕ) : K :=
  (2:K)*c*(∑ q ∈ Finset.Ico Q (2*Q), (q.totient:K))

def shellRemainder {K : Type*} [Field K] {m : ℕ}
    (Z : RootCharacter K (3^m)) (Q c : ℕ) (a : Word m) : K :=
  ∑ q ∈ Finset.Ico Q (2*Q), ∑ d ∈ q.divisors,
    (ArithmeticFunction.moebius d:K)*windowRemainder Z (ternaryNumerator a) (q/d) c

/-- Per-word numerator count: explicit totient zero mode and exact
oscillatory remainder. Q>1 removes the unit-denominator mode. -/
theorem BD_hit_trace_split {K : Type*} [Field K] {m Q c : ℕ}
    (Z : RootCharacter K (3^m)) (a : Word m)
    (hQ : 1 < Q) (hs : 2*c*(2*Q) < 3^m) :
    ((3^m:ℕ):K)*(hitMultiplicity Q c a:K) =
      shellZero K Q c + shellRemainder Z Q c a := by
  classical
  rw [BD_hit_shell_numerators a]
  push_cast
  rw [Finset.mul_sum]
  calc
    _ = ∑ q ∈ Finset.Ico Q (2*Q),
        ((2:K)*c*q.totient +
          ∑ d ∈ q.divisors,
            (ArithmeticFunction.moebius d:K)*windowRemainder Z (ternaryNumerator a) (q/d) c) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hq' := Finset.mem_Ico.mp hq
      have hqpos : 0 < q := by omega
      have hqone : q ≠ 1 := by omega
      have hs' : 2*c*q < 3^m :=
        (Nat.mul_le_mul_left _ hq'.2.le).trans_lt hs
      have he := BD_reduced_trace_split Z (ternaryNumerator a) q c
        (by positivity) (BD_numerator_le_power a) hqpos hqone hs'
      push_cast at he
      exact he
    _ = _ := by
      unfold shellZero shellRemainder
      rw [Finset.sum_add_distrib,Finset.mul_sum]

/-- Every collection of digit words has exactly the same per-word
zero mode and its own summed nonzero-mode discrepancy. -/
theorem BD_subset_trace_split {K : Type*} [Field K] {m Q c : ℕ}
    (Z : RootCharacter K (3^m)) (S : Finset (Word m))
    (hQ : 1 < Q) (hs : 2*c*(2*Q) < 3^m) :
    ((3^m:ℕ):K)*(∑ a ∈ S, (hitMultiplicity Q c a:K)) =
      (S.card:K)*shellZero K Q c +
        ∑ a ∈ S, shellRemainder Z Q c a := by
  classical
  rw [Finset.mul_sum]
  simp_rw [BD_hit_trace_split Z _ hQ hs]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]

/-- Exact analytical pendant of the local parent hit count. -/
theorem BD_prefixMass_trace_split {K : Type*} [Field K] {h m Q c : ℕ}
    (Z : RootCharacter K (3^m)) (hh : h ≤ m) (w : Word h)
    (hQ : 1 < Q) (hs : 2*c*(2*Q) < 3^m) :
    ((3^m:ℕ):K)*(prefixMass hh (hitMultiplicity Q c) w:K) =
      ((extensions hh w).card:K)*shellZero K Q c +
        ∑ a ∈ extensions hh w, shellRemainder Z Q c a := by
  classical
  unfold prefixMass
  push_cast
  have he := BD_subset_trace_split Z (extensions hh w) hQ hs
  push_cast at he
  exact he

/-- Exact global shell trace; the arithmetic upper bound is now a
bound solely for the summed nonzero character remainder. -/
theorem BD_totalHits_trace_split {K : Type*} [Field K]
    (t : ℝ) (j : ℕ) (Z : RootCharacter K (3^shellDepth t j))
    (hQ : 1 < shellQ j) (hs : 2*2*(2*shellQ j) < 3^shellDepth t j) :
    ((3^shellDepth t j:ℕ):K)*(totalHits t j:K) =
      ((2^shellDepth t j:ℕ):K)*shellZero K (shellQ j) 2 +
        ∑ a : Word (shellDepth t j), shellRemainder Z (shellQ j) 2 a := by
  classical
  unfold totalHits
  push_cast
  have he := BD_subset_trace_split Z (Finset.univ : Finset (Word (shellDepth t j))) hQ hs
  simpa [Word] using he

#print axioms BD_hit_trace_split
#print axioms BD_subset_trace_split
#print axioms BD_prefixMass_trace_split
#print axioms BD_totalHits_trace_split

end
end BugeaudDurand.PrefixTrace
