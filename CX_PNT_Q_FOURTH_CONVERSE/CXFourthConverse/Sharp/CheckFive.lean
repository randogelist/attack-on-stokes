import CXFourthConverse.Sharp.Spine.Five

/-!
Separate kernel reduction test. This is outside the default sharp import path.
Use the minimum-factor decider rather than extracting the full prime product
as a decimal numeral. No native compiler trust axiom is used.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

private def fiveTerm (p : ℕ) : ℕ :=
  @ite ℕ p.Prime (Nat.decidablePrime' p) (p^(625-p)) 1

private def fiveProd : ℕ → ℕ
  | 0 => 1
  | n+1 => fiveProd n * fiveTerm n

private theorem fiveProd_eq (n : ℕ) :
    fiveProd n = ∏ p ∈ Finset.range n, (if p.Prime then p^(625-p) else 1) := by
  induction n with
  | zero => simp [fiveProd]
  | succ n ih =>
    rw [fiveProd, Finset.prod_range_succ, ih]
    unfold fiveTerm
    rw [← Nat.decidablePrime_csimp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem five_bound : FiveBound := by
  unfold FiveBound primeProduct
  rw [← fiveProd_eq]
  decide +kernel

theorem fail_five : ¬Test 5 := fail_five_of_bound five_bound

#print axioms five_bound
#print axioms fail_five

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp
