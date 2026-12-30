import BUGEAUD_DURAND.ComplexCharacter

/-! Exact zero/nonzero-mode decomposition of the window trace and
Möbius-weighted constant coefficient. This does not claim cancellation. -/
namespace BugeaudDurand.TraceRemainder

open scoped BigOperators ArithmeticFunction.Moebius
open BugeaudDurand.CyclicCharacter BugeaudDurand.FourierWindow
open BugeaudDurand.ShellCharacter BugeaudDurand.Native

noncomputable section

def windowRemainder {K : Type*} [Field K] {M : ℕ} (Z : RootCharacter K M)
    (a b c : ℕ) : K :=
  ∑ s ∈ residueWindow M b c,
    ∑ l ∈ Finset.Ico 1 M, Z.z^(l*phase M (b*a%M) s)

/-- At fine scale, the zero mode of the literal convolution is just
the exact window cardinality, with all oscillations in nonzero modes. -/
theorem BD_windowTrace_split {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (a b c : ℕ)
    (hM : 0 < M) (hs : 2*c*b < M) :
    windowTrace Z a b c =
      ((2*c*b+1:ℕ):K)+windowRemainder Z a b c := by
  classical
  have he : Finset.range M = insert 0 (Finset.Ico 1 M) := by
    ext l
    simp only [Finset.mem_range,Finset.mem_insert,Finset.mem_Ico]
    omega
  have hn : (0:ℕ) ∉ Finset.Ico 1 M := by simp
  unfold windowTrace windowRemainder
  simp_rw [he,Finset.sum_insert hn,zero_mul,pow_zero]
  rw [Finset.sum_add_distrib]
  simp [BD_residueWindow_card M b c hs]

theorem BD_totient_divisor_sum (q : ℕ) :
    (∑ d ∈ q.divisors, ArithmeticFunction.moebius d*((q/d:ℕ):ℤ)) =
      (q.totient:ℤ) := by
  have he := BD_totient_zero_mode q
  rw [ArithmeticFunction.mul_apply] at he
  calc
    _ = ∑ i ∈ q.divisorsAntidiagonal, ArithmeticFunction.moebius i.1*(i.2:ℤ) :=
      (Nat.sum_divisorsAntidiagonal (fun d e : ℕ => ArithmeticFunction.moebius d*(e:ℤ)) (n := q)).symm
    _ = _ := by simpa [ArithmeticFunction.id_apply] using he

/-- Zero-mode Möbius coefficient of a positive denominator greater
than one. The unit-boundary term cancels exactly. -/
theorem BD_mobius_window_zero (q c : ℕ) (hq : q ≠ 1) :
    (∑ d ∈ q.divisors, ArithmeticFunction.moebius d *
      ((2*c*(q/d)+1:ℕ):ℤ)) = (2:ℤ)*c*q.totient := by
  classical
  calc
    _ = ∑ d ∈ q.divisors,
        ((2:ℤ)*c*(ArithmeticFunction.moebius d*((q/d:ℕ):ℤ))+
          ArithmeticFunction.moebius d) := by
      apply Finset.sum_congr rfl
      intro d hd
      push_cast
      ring
    _ = (2:ℤ)*c*(∑ d ∈ q.divisors, ArithmeticFunction.moebius d*((q/d:ℕ):ℤ))+
      ∑ d ∈ q.divisors, ArithmeticFunction.moebius d := by
      rw [Finset.sum_add_distrib,Finset.mul_sum]
    _ = _ := by
      rw [BD_totient_divisor_sum,BD_mobius_divisor_sum,ArithmeticFunction.one_apply_ne hq,add_zero]

/-- At every separated denominator, the Möbius trace consists of an
explicit totient term and the exact nonzero-mode remainder. -/
theorem BD_reduced_trace_split {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (a q c : ℕ)
    (hM : 0 < M) (ha : a ≤ M) (hq : 0 < q) (hq1 : q ≠ 1)
    (hs : 2*c*q < M) :
    (M:K)*((BugeaudDurand.MobiusWindows.reducedNumerators M a q c).card:K) =
      (2:K)*c*q.totient +
        ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d:K)*windowRemainder Z a (q/d) c := by
  classical
  rw [BD_reduced_count_character Z a q c hM ha hq hs]
  have hw (d : ℕ) :
      windowTrace Z a (q/d) c = ((2*c*(q/d)+1:ℕ):K)+windowRemainder Z a (q/d) c :=
    BD_windowTrace_split Z a (q/d) c hM
      ((Nat.mul_le_mul_left _ (Nat.div_le_self q d)).trans_lt hs)
  simp_rw [hw,mul_add]
  rw [Finset.sum_add_distrib]
  have he := congrArg (fun x : ℤ => (x:K)) (BD_mobius_window_zero q c hq1)
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] at he
  rw [he]

#print axioms BD_windowTrace_split
#print axioms BD_totient_divisor_sum
#print axioms BD_mobius_window_zero
#print axioms BD_reduced_trace_split

end
end BugeaudDurand.TraceRemainder
