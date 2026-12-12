import KTheta6N.Spine.Middle

/-!
# KTheta exact middle-prime scale valuation

Candidate prepared for external Lean 4.33.0. No Lean execution was used.
This module aims to discharge the exact factorial-scale hypothesis `hscale`
from the previously audited middle-cutoff bridge. It does not establish the
basis, root counts, entry depths, or finite deficit allocation. Those remain
explicit inputs in `F_GV_of_root_cutoff` below.
-/

open Polynomial Finset
open scoped BigOperators

noncomputable section
namespace KTheta.NextMiddle

/-- The p-adic valuation of a finite product of nonzero rational numbers.
This induction follows the finite-product proof already compiled in the
normalizer module. -/
theorem valuation_product (p : ℕ) [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haz := hf a (Finset.mem_insert_self a s)
    have hsz : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValRat.mul haz (Finset.prod_ne_zero_iff.mpr hsz), ih hsz]

/-- The explicit integer `Profile.sigma` is the actual p-adic valuation of
the frozen scalar `Family.scale`. No root or prime-band premise is needed. -/
theorem sigma_eq_scale_valuation (n p : ℕ) [Fact p.Prime] :
    Normalization.Profile.sigma n p = padicValRat p (Family.scale n) := by
  classical
  have hf (m : ℕ) : (Nat.factorial m : ℚ) ≠ 0 := by positivity
  have hfour : (4 : ℚ) ≠ 0 := by norm_num
  have hfourval : padicValRat p (4 : ℚ) = (padicValNat p 4 : ℤ) := by
    rw [show (4 : ℚ) = ((4 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
  have hA : (Nat.factorial (8*n) : ℚ) ^ (12*n) ≠ 0 :=
    pow_ne_zero _ (hf (8*n))
  have hB : (4 : ℚ) ^ (6*n-1) ≠ 0 := pow_ne_zero _ hfour
  have hC : (Nat.factorial n : ℚ) ^ (60*n) ≠ 0 :=
    pow_ne_zero _ (hf n)
  have hD : (∏ j ∈ Finset.Ico 1 (6*n),
      (Nat.factorial (2*j) : ℚ) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hf (2*j)))
  have hproduct : padicValRat p (∏ j ∈ Finset.Ico 1 (6*n),
      (Nat.factorial (2*j) : ℚ) ^ 2) =
      ∑ j ∈ Finset.Ico 1 (6*n),
        (2 : ℤ) * (padicValNat p (Nat.factorial (2*j)) : ℤ) := by
    rw [valuation_product p _ _ (fun j _ => pow_ne_zero _ (hf (2*j)))]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [padicValRat.pow, padicValRat.of_nat, Nat.cast_ofNat]
  unfold Family.scale Normalization.Profile.sigma Normalization.Profile.factorialValuation
  rw [padicValRat.div (mul_ne_zero hA hB) (mul_ne_zero hC hD),
    padicValRat.mul hA hB, padicValRat.mul hC hD, hproduct]
  simp only [padicValRat.pow, hfourval, padicValRat.of_nat, Int.ofNat_eq_natCast,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [Finset.mul_sum]
  ring

/-- The audited middle-cutoff theorem no longer needs a scale-valuation
hypothesis once the concrete factorial identity above is supplied. -/
theorem F_GV_of_root_cutoff (n p : ℕ) [Fact p.Prime]
    (hn : Normalization.Profile.localThreshold ≤ n) (hsmall : n < 108*p)
    (E : Fin (6*n) → ℚ[X])
    (hE : ∀ a, (E a).natDegree < 6*n)
    (hU : (NormMiddle.coeffMatrix E).det = 1)
    (t : Fin (6*n) → ℚ)
    (M : Fin (6*n) → Fin (6*n) → Multiset ℤ)
    (hM : ∀ a b, Apery.tpol (M a b) = Family.D n ^ 5 * E a * E b)
    (hcard : ∀ a b, (M a b).card ≤ 17*n)
    (hβ : ∀ a b (c : ZMod p), (t a+t b)/2 ≤
      ((if c = 0 then 5 else 0) +
        ((M a b).filter fun γ : ℤ => (γ : ZMod p) = c).card +
        ((M a b).filter fun γ : ℤ => (γ : ZMod p) = -c).card : ℕ) -
      (Apery.plc p (Apery.PlK (8*n)) c).card)
    (hdeficit : ∑ a, max 0 ((Normalization.Profile.middleLevel n p : ℚ) - t a) ≤
      ((∑ c ∈ Finset.range (p/2+1),
        Normalization.Profile.middleDeficit n p c : ℤ) : ℚ)) :
    Apery.GV p (Family.F n) (Normalization.Profile.Lmiddle n p : ℚ) := by
  have hsizes := CustomMiddle.middle_size_conditions n p hn hsmall
  have hentry : ∀ a b, Apery.GV p
      (Apery.μX (8*n) (Family.D n ^ 5 * E a * E b)) ((t a+t b)/2-4) := by
    intro a b
    have h := NormMiddle.full_GV_of_roots n p hsizes.1 (M a b) (hcard a b)
      hsizes.2 ((t a+t b)/2) (hβ a b)
    rwa [hM a b] at h
  have hscale : (Normalization.Profile.sigma n p : ℚ) =
      (padicValRat p (Family.scale n) : ℚ) := by
    exact congrArg (fun z : ℤ => (z : ℚ)) (sigma_eq_scale_valuation n p)
  exact CustomMiddle.F_GV_of_middle_cutoff_witness n p E hE hU t hentry hscale hdeficit

end KTheta.NextMiddle
end
