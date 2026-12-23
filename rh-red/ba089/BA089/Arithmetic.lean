import RHRedWeakPNT.M40.Bridge
import BA089.Zeros
import ZETA7_GDMRH_CONDITIONAL.Spine.PrimitiveEulerResponse
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-! Arithmetic side of the even real samples of the completed logarithmic
derivatives. The principal character contributes both polar terms. At level
two every character is even, while the other levels split evenly. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section

namespace GPArithmetic.M40.BridgeDraft

open GPArithmetic.M149 Finset DirichletCharacter
open LanglandsAssembly.AHVRPNTSharpCutoff

private theorem neg_one_mod_two : (-1 : ZMod 2) = 1 := by decide

open scoped Classical

variable {q : ℕ} [NeZero q]

/- The real gamma correction includes the factor π^(-s/2). -/
private def sampleGamma (x : ℝ) : ℝ :=
  ((Complex.digamma ((x : ℂ) / 2)).re - Real.log Real.pi) / 2

private theorem digamma_step_real (x : ℝ) (hx : 0 < x) :
    (Complex.digamma ((x : ℂ) / 2 + 1)).re =
      (Complex.digamma ((x : ℂ) / 2)).re + 2 / x := by
  have hn : ∀ m : ℕ, (x : ℂ) / 2 ≠ -(m : ℂ) := by
    intro m he
    have hr := congrArg Complex.re he
    rw [Complex.div_ofNat_re, Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [Complex.digamma_apply_add_one _ hn, Complex.add_re, inv_div]
  have h : (2 : ℂ) / (x : ℂ) = ((2 / x : ℝ) : ℂ) := by rw [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [h, Complex.ofReal_re]

private theorem sampleGamma_step (x : ℝ) (hx : 0 < x) :
    sampleGamma (x+2) = sampleGamma x + 1 / x := by
  unfold sampleGamma
  rw [show ((↑(x+2 : ℝ) : ℂ) / 2) = (x : ℂ) / 2 + 1 by push_cast; ring,
    digamma_step_real x hx]
  ring

private theorem sampleGamma_two : sampleGamma 2 = -gammaConstant / 2 := by
  unfold sampleGamma gammaConstant
  rw [show (↑(2 : ℝ) : ℂ) / 2 = 1 by norm_num, Complex.digamma_one,
    Complex.neg_re, Complex.ofReal_re, Real.eulerMascheroniConstant_eq_neg_deriv]
  ring

private theorem sampleGamma_three :
    sampleGamma 3 = -gammaConstant / 2 + 1 - Real.log 2 := by
  have hh : sampleGamma 1 = -gammaConstant / 2 - Real.log 2 := by
    have hl : Complex.log 2 = (Real.log 2 : ℂ) := by
      simpa only [Complex.ofReal_ofNat] using
        (Complex.ofReal_log (show (0 : ℝ) ≤ 2 by norm_num)).symm
    unfold sampleGamma gammaConstant
    rw [Complex.ofReal_one, Complex.digamma_one_half, hl,
      Real.eulerMascheroniConstant_eq_neg_deriv]
    norm_num [Complex.mul_re]
    rw [hl, Complex.ofReal_re]
    ring
  rw [show (3 : ℝ) = 1 + 2 by norm_num, sampleGamma_step _ zero_lt_one, hh]
  ring

private theorem characterParity (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (∑ χ : DirichletCharacter ℂ q, (χ (-1)).re) = d q - 2 * oddCount q := by
  rw [← Complex.re_sum, DirichletCharacter.sum_characters_eq ℂ]
  by_cases he : q = 2
  · subst q
    rw [if_pos neg_one_mod_two]
    simp [d, oddCount]
  · letI : Fact (2 < q) := ⟨by omega⟩
    rw [if_neg ZMod.neg_one_ne_one, Complex.zero_re, oddCount, if_neg he]
    ring

private theorem sumByParity (q : ℕ) [NeZero q] (hq : 2 ≤ q) (x y : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, if χ.Even then x else y) =
      evenCount q * x + oddCount q * y := by
  have hc : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ((x+y)/2 + (χ (-1)).re * ((x-y)/2)) := by
      apply Finset.sum_congr rfl
      intro χ _
      rcases χ.even_or_odd with h | h
      · rw [if_pos h, show χ (-1) = 1 from h, Complex.one_re]
        ring
      · rw [if_neg (DirichletCharacter.Odd.not_even χ h), show χ (-1) = -1 from h, Complex.neg_re, Complex.one_re]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul,
        ← Finset.sum_mul, characterParity q hq]
      unfold evenCount d
      ring

private theorem gammaProgression (q r : ℕ) :
    evenCount q * sampleGamma (shift r) + oddCount q * sampleGamma ((shift r : ℝ)+1) =
      -(d q * gammaMean q) / 2 +
      ∑ i ∈ Finset.range r, (evenCount q / (2*(i : ℝ)+2) + oddCount q / (2*(i : ℝ)+3)) := by
  induction r with
  | zero =>
    rw [show shift 0 = 2 by rfl, Nat.cast_ofNat, show (2 : ℝ)+1 = 3 by norm_num,
      sampleGamma_two, sampleGamma_three, Finset.sum_range_zero, add_zero]
    unfold evenCount oddCount gammaMean
    split_ifs <;> ring
  | succ r ih =>
    have hp : (0 : ℝ) < shift r := by unfold shift; positivity
    have hs : (shift (r+1) : ℝ) = (shift r : ℝ)+2 := by unfold shift; push_cast <;> ring
    have hr : (shift r : ℝ) = 2*(r : ℝ)+2 := by unfold shift; push_cast <;> ring
    rw [hs, sampleGamma_step _ hp,
      show (shift r : ℝ)+2+1 = (shift r : ℝ)+1+2 by ring,
      sampleGamma_step ((shift r : ℝ)+1) (by positivity), Finset.sum_range_succ, ← add_assoc, ← ih,
      ← hr, show 2*(r : ℝ)+3 = (shift r : ℝ)+1 by rw [hr]; ring]
    ring

/- Separate a finite elementary response and a Dirichlet series response.
The latter is the logarithmic derivative, so the prime sum has the opposite sign. -/
private def elementaryResponse (χ : DirichletCharacter ℂ q) (s : ℝ) : ℝ :=
  Real.log χ.conductor / 2 +
    (if χ.Even then sampleGamma s else sampleGamma (s+1)) +
    (if χ = 1 then 1/s + 1/(s-1) else 0)

private theorem sum_elementary (q : ℕ) [NeZero q] (hq : 2 ≤ q) (r : ℕ) :
    (∑ χ : DirichletCharacter ℂ q, elementaryResponse χ (shift r)) = arch q r := by
  have hp (s : ℝ) : (∑ χ : DirichletCharacter ℂ q,
      if χ = 1 then 1/s + 1/(s-1) else 0) = 1/s + 1/(s-1) :=
    Fintype.sum_ite_eq' (1 : DirichletCharacter ℂ q) (fun _ => 1/s + 1/(s-1))
  unfold elementaryResponse
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, hp,
    sumByParity q hq, gammaProgression q r]
  unfold arch J conductorTotal
  ring

private def logSlopeAt (χ : DirichletCharacter ℂ q) (s : ℕ) : ℝ :=
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  (deriv (LFunction χ.primitiveCharacter) (s : ℂ) / LFunction χ.primitiveCharacter (s : ℂ)).re

private theorem realPart_sample (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    (s : ℕ) (hs : 2 ≤ s) :
    (deriv (completion χ) (s : ℂ) / completion χ (s : ℂ)).re =
      Real.log q / 2 +
        (if χ.Even then sampleGamma s else sampleGamma ((s : ℝ)+1)) +
        (if q = 1 then 1/(s : ℝ) + 1/((s : ℝ)-1) else 0) +
        (deriv (LFunction χ) (s : ℂ) / LFunction χ (s : ℂ)).re := by
  have ht : 1 < (s : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast (show 1 < s by omega)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hiv : ((s : ℂ)⁻¹).re = 1 / (s : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
  have hpole : (1 / ((s : ℂ) - 1)).re = 1 / ((s : ℝ) - 1) := by
    have hh : (1 : ℂ) / ((s : ℂ) - 1) = ((1 / ((s : ℝ) - 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [hh, Complex.ofReal_re]
  rw [Zeta7GDMRH.primitiveCompletionResponse_euler χ hp ht]
  simp only [completionCorrection, sampleGamma, Real.log_div hq Real.pi_ne_zero]
  split_ifs <;>
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.zero_re, add_zero,
      hiv, hpole] <;> ring

private theorem primitive_parity (χ : DirichletCharacter ℂ q) :
    χ.primitiveCharacter.Even ↔ χ.Even := by
  have h : χ.primitiveCharacter (-1) = χ (-1) := by
    simpa only [Int.cast_neg, Int.cast_one] using
      (primitiveCharacter_apply_of_isCoprime χ (a := -1) isCoprime_one_left.neg_left)
  unfold DirichletCharacter.Even
  rw [h]

private theorem character_response (χ : DirichletCharacter ℂ q) (s : ℕ) (hs : 2 ≤ s) :
    (UniversalRR.centeredData (inducer χ)).rrFull ((s : ℝ) - 1/2) =
      elementaryResponse χ s + logSlopeAt χ s := by
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hcenter : (1 : ℂ)/2 + (↑((s : ℝ) - 1/2) : ℂ) = s := by push_cast; ring
  rw [UniversalRR.full_eq_xi, hcenter]
  change (deriv (completion χ.primitiveCharacter) (s : ℂ) /
    completion χ.primitiveCharacter (s : ℂ)).re = _
  rw [realPart_sample χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hs]
  simp only [elementaryResponse, logSlopeAt, primitive_parity,
    DirichletCharacter.eq_one_iff_conductor_eq_one]

private theorem logSlopeSeries (χ : DirichletCharacter ℂ q) (s : ℕ) (hs : 2 ≤ s) :
    HasSum (fun n : ℕ => (χ (n : ZMod q)).re * ArithmeticFunction.vonMangoldt n / (n : ℝ)^s)
      (-(deriv (LFunction χ) (s : ℂ) / LFunction χ (s : ℂ)).re) := by
  have ht : 1 < (s : ℂ).re := by rw [Complex.natCast_re]; exact_mod_cast (show 1 < s by omega)
  have h := LSeriesSummable_twist_vonMangoldt χ ht
  unfold LSeriesSummable at h
  rw [deriv_LFunction_eq_deriv_LSeries _ ht, LFunction_eq_LSeries _ ht, ← Complex.neg_re,
    ← neg_div, ← LSeries_twist_vonMangoldt_eq _ ht]
  refine (Complex.hasSum_re h.hasSum).congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_natCast]
  change _ = (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) / (n : ℂ)^s).re
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem primeSeries_slope (q : ℕ) [NeZero q] (s : ℕ) (hs : 2 ≤ s) :
    HasSum (fun m : ℕ => ∑ χ : DirichletCharacter ℂ q,
      (primitiveValue m χ).re * ArithmeticFunction.vonMangoldt m / (m : ℝ)^s)
      (-(∑ χ : DirichletCharacter ℂ q, logSlopeAt χ s)) := by
  let f := fun (χ : DirichletCharacter ℂ q) (m : ℕ) =>
    (primitiveValue m χ).re * ArithmeticFunction.vonMangoldt m / (m : ℝ)^s
  rw [← Finset.sum_neg_distrib]
  refine hasSum_sum (f := f) fun χ _ => ?_
  letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  exact logSlopeSeries χ.primitiveCharacter s hs

/-- Absolute convergence on the integer samples, with the original level
characters indexing the primitive values even at bad primes. -/
theorem primeSeries_hasSum (q : ℕ) [NeZero q] (s : ℕ) (hs : 2 ≤ s) :
    HasSum (fun m : ℕ => ∑ χ : DirichletCharacter ℂ q,
      (primitiveValue m χ).re * ArithmeticFunction.vonMangoldt m / (m : ℝ)^s)
      (primeSeries q s) :=
  (primeSeries_slope q s hs).summable.hasSum

/-- The arithmetic response of the completed functions at every even
sample, summed without normalizing by the number of characters. -/
theorem sum_response (q : ℕ) [NeZero q] (hq : 2 ≤ q) (r : ℕ) :
    (∑ χ : DirichletCharacter ℂ q,
      (UniversalRR.centeredData (inducer χ)).rrFull ((shift r : ℝ) - 1/2)) =
        arch q r - primeSeries q (shift r) := by
  have hs : 2 ≤ shift r := by unfold shift; omega
  have hprime : primeSeries q (shift r) =
      -(∑ χ : DirichletCharacter ℂ q, logSlopeAt χ (shift r)) :=
    (primeSeries_slope q (shift r) hs).tsum_eq
  rw [← sum_elementary q hq r, hprime, sub_neg_eq_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun χ _ => character_response χ (shift r) hs

#print axioms primeSeries_hasSum
#print axioms sum_response

end GPArithmetic.M40.BridgeDraft
end
