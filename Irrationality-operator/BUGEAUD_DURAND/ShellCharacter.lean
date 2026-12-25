import BUGEAUD_DURAND.CyclicCharacter

/-! Exact character receiver for the actual rational-hit shell.
RootCharacter is the cyclic representation input, not a cancellation
estimate. No bound on a nonzero Fourier mode is asserted. -/
namespace BugeaudDurand.ShellCharacter

open scoped BigOperators ArithmeticFunction.Moebius
open BugeaudDurand.Prefix BugeaudDurand.ResidueCount BugeaudDurand.MobiusWindows
open BugeaudDurand.ShellMobius BugeaudDurand.UpperShell
open BugeaudDurand.FourierWindow BugeaudDurand.CyclicCharacter

noncomputable section

def windowTrace {K : Type*} [Field K] {M : ℕ} (Z : RootCharacter K M)
    (a b c : ℕ) : K :=
  ∑ s ∈ residueWindow M b c,
    ∑ l ∈ Finset.range M, Z.z^(l*phase M (b*a%M) s)

/-- Raw counts match the exact cyclic convolution at the fine scale. -/
theorem BD_raw_count_character {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (a b c : ℕ)
    (hM : 0 < M) (ha : a ≤ M) (hs : 2*c*b < M) :
    (M:K)*((rawNumerators M a b c).card:K) = windowTrace Z a b c := by
  classical
  have hr := Nat.mod_lt (b*a) hM
  have he : (rawNumerators M a b c).card =
      if b*a%M ∈ residueWindow M b c then 1 else 0 := by
    rw [BD_rawNumerator_residue_count M a b c hM ha hs]
    have hi := BD_residueWindow_selector M b c (b*a%M) hM hr hs
    split_ifs at hi ⊢ <;> omega
  unfold windowTrace
  rw [BD_window_reconstruction Z hM (b*a%M) b c hr,he]
  split_ifs <;> simp

/-- Fixed denominator reduced fractions preserve the cyclic trace
under the exact Möbius weights. -/
theorem BD_reduced_count_character {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (a q c : ℕ)
    (hM : 0 < M) (ha : a ≤ M) (hq : 0 < q) (hs : 2*c*q < M) :
    (M:K)*((reducedNumerators M a q c).card:K) =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d:K)*windowTrace Z a (q/d) c := by
  classical
  have he := congrArg (fun x : ℤ => (x:K)) (BD_reducedNumerator_mobius M a q c hq)
  push_cast at he
  rw [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hs' : 2*c*(q/d) < M :=
    (Nat.mul_le_mul_left _ (Nat.div_le_self q d)).trans_lt hs
  rw [← BD_raw_count_character Z a (q/d) c hM ha hs']
  ring

/-- Shell trace on the literal native hit alphabet. -/
theorem BD_hit_shell_character {K : Type*} [Field K] {m Q c : ℕ}
    (Z : RootCharacter K (3^m)) (a : Word m)
    (hQ : 0 < Q) (hs : 2*c*(2*Q) < 3^m) :
    ((3^m:ℕ):K)*(hitMultiplicity Q c a:K) =
      ∑ q ∈ Finset.Ico Q (2*Q), ∑ d ∈ q.divisors,
        (ArithmeticFunction.moebius d:K)*windowTrace Z (ternaryNumerator a) (q/d) c := by
  classical
  rw [BD_hit_shell_numerators a]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hq' := Finset.mem_Ico.mp hq
  have hs' : 2*c*q < 3^m :=
    (Nat.mul_le_mul_left _ hq'.2.le).trans_lt hs
  have he := BD_reduced_count_character Z (ternaryNumerator a) q c
    (by positivity) (BD_numerator_le_power a) (hQ.trans_le hq'.1) hs'
  push_cast at he
  exact he

/-- Single trace identity for the actual upper cover's totalHits.
A bound for this trace is the remaining A-side analysis target. -/
theorem BD_totalHits_character {K : Type*} [Field K]
    (t : ℝ) (j : ℕ) (Z : RootCharacter K (3^shellDepth t j))
    (hs : 2*2*(2*shellQ j) < 3^shellDepth t j) :
    ((3^shellDepth t j:ℕ):K)*(totalHits t j:K) =
      ∑ a : Word (shellDepth t j),
        ∑ q ∈ Finset.Ico (shellQ j) (2*shellQ j),
          ∑ d ∈ q.divisors,
            (ArithmeticFunction.moebius d:K)*windowTrace Z (ternaryNumerator a) (q/d) 2 := by
  classical
  unfold totalHits
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have he := BD_hit_shell_character Z a (BD_shellQ_pos j) hs
  push_cast at he
  exact he

#print axioms BD_raw_count_character
#print axioms BD_reduced_count_character
#print axioms BD_hit_shell_character
#print axioms BD_totalHits_character

end
end BugeaudDurand.ShellCharacter
