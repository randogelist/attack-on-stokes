import Zeta7Native.PoleMomentPencil_uncompiled
import Zeta7Spine.NativeMomentCompatibility_uncompiled
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Finset.Sort

/-!
N04/N05 exact finite pole-pencil compatibility candidate. The original
Mathlib moment definitions remain the reference, not an external
assumption. The list readout is allowed to retain trailing zeroes.

The transfer covers every finite rational numerator polynomial via
toPolynomial_surjective. It does not assert an analytic moment identity,
positivity, Kummer/Smith estimates, recovery, or any of RE-01 through RE-04.
This file is intentionally outside the current generated-bundle recipe.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Polynomial

namespace Zeta7Spine.NativePoleMomentCompatibility

open Zeta7Spine.NativeMomentCompatibility
open Zeta7Native

namespace Ref
export Zeta7Spine.AffineMomentDeterminant
  (polePolynomial quotientMoment residueDenominator residue
   monomialMoment polynomialMoment harmonicSeven momentIntercept momentSlope
   interceptMatrix slopeMatrix momentDeterminant)
end Ref

theorem toPolynomial_eval (p : RatPolynomial) (x : ℚ) :
    (toPolynomial p).eval x = evalRat p x := by
  induction p with
  | nil => simp [toPolynomial, evalRat_nil]
  | cons c cs ih =>
      simp only [toPolynomial, eval_add, eval_C, eval_mul, eval_X, ih, evalRat_cons]

theorem toPolynomial_shift (n : Nat) (p : RatPolynomial) :
    toPolynomial (shiftPoly n p) = toPolynomial p * X ^ n := by
  induction n with
  | zero => simp [shiftPoly]
  | succ n ih =>
      simp only [shiftPoly, toPolynomial, map_zero, zero_add, ih, pow_succ]
      ring

/-- All rational polynomial inputs have a list representation. -/
theorem toPolynomial_surjective : Function.Surjective toPolynomial := by
  intro P
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨polyAdd a b, by rw [toPolynomial_add, ha, hb]⟩
  | monomial n c =>
      refine ⟨shiftPoly n [c], ?_⟩
      rw [toPolynomial_shift]
      simp [toPolynomial, C_mul_X_pow_eq_monomial]

theorem toPolynomial_coeff_outside (p : RatPolynomial) (i : Nat)
    (hi : p.length ≤ i) : (toPolynomial p).coeff i = 0 := by
  induction p generalizing i with
  | nil => simp [toPolynomial]
  | cons c cs ih =>
      cases i with
      | zero => simp at hi
      | succ i =>
          simp only [toPolynomial, coeff_add, coeff_C_succ, coeff_X_mul, zero_add]
          exact ih i (Nat.le_of_succ_le_succ hi)

private theorem momentFrom_eq_fin (k : Nat) (p : RatPolynomial) :
    polynomialMomentFrom k p =
      ∑ i : Fin p.length, (toPolynomial p).coeff i.val *
        Ref.monomialMoment (k + i.val) := by
  induction p generalizing k with
  | nil => simp [polynomialMomentFrom]
  | cons c cs ih =>
      rw [polynomialMomentFrom, monomialMomentCore_eq, ih]
      rw [Fin.sum_univ_succ]
      simp only [toPolynomial, coeff_add, coeff_C_zero, coeff_X_mul_zero,
        add_zero, Fin.val_zero, Fin.val_succ, coeff_C_succ, coeff_X_mul, zero_add]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.add_assoc, Nat.add_comm 1 i.val, ← Nat.add_assoc]

/-- Equality of the finite moment, including zero and trailing-zero lists. -/
theorem polynomialMomentCore_eq (p : RatPolynomial) :
    polynomialMomentCore p = Ref.polynomialMoment (toPolynomial p) := by
  calc
    polynomialMomentCore p =
        ∑ i : Fin p.length, (toPolynomial p).coeff i.val *
          Ref.monomialMoment i.val := by
      simpa only [polynomialMomentCore, Nat.zero_add] using momentFrom_eq_fin 0 p
    _ = ∑ i ∈ Finset.range p.length,
          (toPolynomial p).coeff i * Ref.monomialMoment i := by
      rw [Fin.sum_univ_eq_sum_range]
    _ = Ref.polynomialMoment (toPolynomial p) := by
      symm
      unfold Zeta7Spine.AffineMomentDeterminant.polynomialMoment
      apply Finset.sum_subset
      · intro i hi
        apply Finset.mem_range.mpr
        by_contra hn
        exact (Polynomial.mem_support_iff.mp hi)
          (toPolynomial_coeff_outside p i (Nat.le_of_not_gt hn))
      · intro i _ hi
        have hzero : (toPolynomial p).coeff i = 0 := by
          by_contra hn
          exact hi (Polynomial.mem_support_iff.mpr hn)
        rw [hzero, zero_mul]

/-- Polynomial identity, not merely pointwise equality on a sample. -/
theorem syntheticSplit_toPolynomial (r : ℚ) (p : RatPolynomial) :
    toPolynomial p = C (syntheticSplit r p).1 +
      (X - C r) * toPolynomial (syntheticSplit r p).2 := by
  induction p with
  | nil => simp [syntheticSplit, toPolynomial]
  | cons c cs ih =>
      cases cs with
      | nil => simp [syntheticSplit, toPolynomial]
      | cons d ds =>
          change C c + X * toPolynomial (d :: ds) =
            C (c + r * (syntheticSplit r (d :: ds)).1) +
              (X - C r) * (C (syntheticSplit r (d :: ds)).1 +
                X * toPolynomial (syntheticSplit r (d :: ds)).2)
          rw [ih, map_add, map_mul]
          ring

theorem syntheticSplit_quotient_eq (r : ℚ) (p : RatPolynomial) :
    toPolynomial (syntheticSplit r p).2 = toPolynomial p /ₘ (X - C r) := by
  symm
  apply (Polynomial.div_modByMonic_unique
    (toPolynomial (syntheticSplit r p).2) (C (syntheticSplit r p).1)
    (monic_X_sub_C r) ⟨(syntheticSplit_toPolynomial r p).symm, ?_⟩).1
  rw [degree_X_sub_C]
  exact degree_C_lt

/-- Sequential quotients by monic factors are the quotient by their product.
This does not require the factors to be coprime or the numerator divisible. -/
theorem divByMonic_product (P A B : ℚ[X]) (hA : A.Monic) (hB : B.Monic) :
    P /ₘ (A * B) = (P /ₘ A) /ₘ B := by
  refine (Polynomial.div_modByMonic_unique
    ((P /ₘ A) /ₘ B) (P %ₘ A + A * ((P /ₘ A) %ₘ B))
    (hA.mul hB) ⟨?_, ?_⟩).1
  · calc
      (P %ₘ A + A * ((P /ₘ A) %ₘ B)) + (A * B) * ((P /ₘ A) /ₘ B) =
          P %ₘ A + A * (((P /ₘ A) %ₘ B) + B * ((P /ₘ A) /ₘ B)) := by ring
      _ = P := by rw [modByMonic_add_div, modByMonic_add_div]
  · have hB0 : (0 : WithBot Nat) ≤ B.degree := by
      rw [degree_eq_natDegree hB.ne_zero]
      exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    have hAprod : A.degree ≤ (A * B).degree := by
      rw [degree_mul]
      calc
        A.degree = A.degree + 0 := (add_zero _).symm
        _ ≤ A.degree + B.degree := add_le_add_left hB0 _
    have hfirst : (P %ₘ A).degree < (A * B).degree :=
      (degree_modByMonic_lt P hA).trans_le hAprod
    have hsecond : (A * ((P /ₘ A) %ₘ B)).degree < (A * B).degree := by
      rw [degree_mul, degree_mul]
      exact WithBot.add_lt_add_left (degree_ne_bot.mpr hA.ne_zero)
        (degree_modByMonic_lt (P /ₘ A) hB)
    exact (degree_add_le _ _).trans_lt (max_lt hfirst hsecond)

def rootsPolynomial : List ℚ → ℚ[X]
  | [] => 1
  | r :: rs => (X - C r) * rootsPolynomial rs

theorem rootsPolynomial_monic (rs : List ℚ) :
    (rootsPolynomial rs).Monic := by
  induction rs with
  | nil => exact monic_one
  | cons r rs ih => exact (monic_X_sub_C r).mul ih

theorem quotientByRoots_toPolynomial (rs : List ℚ) (p : RatPolynomial) :
    toPolynomial (quotientByRoots rs p) = toPolynomial p /ₘ rootsPolynomial rs := by
  induction rs generalizing p with
  | nil => simp [quotientByRoots, rootsPolynomial]
  | cons r rs ih =>
      rw [quotientByRoots, ih, syntheticSplit_quotient_eq, rootsPolynomial,
        divByMonic_product _ _ _ (monic_X_sub_C r) (rootsPolynomial_monic rs)]

theorem poleRoots_polynomial_eq (h : Nat) (poles : Fin h → Nat) :
    rootsPolynomial (poleRoots h poles) = Ref.polePolynomial poles := by
  induction h with
  | zero => simp [poleRoots, rootsPolynomial, Zeta7Spine.AffineMomentDeterminant.polePolynomial]
  | succ h ih =>
      rw [poleRoots, rootsPolynomial, ih]
      unfold Zeta7Spine.AffineMomentDeterminant.polePolynomial
      rw [Fin.prod_univ_succ]
      simp only [map_neg, sub_neg_eq_add]

theorem quotientMomentCore_eq {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) (n : Nat) :
    toPolynomial (quotientMomentCore W poles n) =
      Ref.quotientMoment (toPolynomial W) poles n := by
  rw [quotientMomentCore, quotientByRoots_toPolynomial, toPolynomial_shift,
    poleRoots_polynomial_eq]
  rfl

theorem productRatFin_eq_prod (n : Nat) (f : Fin n → ℚ) :
    productRatFin n f = ∏ i : Fin n, f i := by
  induction n with
  | zero => simp [productRatFin]
  | succ n ih => rw [productRatFin, Fin.prod_univ_succ, ih]

theorem residueDenominatorCore_eq {h : Nat} (poles : Fin h → Nat) (j : Fin h) :
    residueDenominatorCore poles j = Ref.residueDenominator poles j := by
  let f : Fin h → ℚ := fun l =>
    if l = j then 1 else (poles l : ℚ) ^ (2 : Nat) - (poles j : ℚ) ^ (2 : Nat)
  change productRatFin h f =
    ∏ l ∈ Finset.univ.erase j, ((poles l : ℚ) ^ (2 : Nat) - (poles j : ℚ) ^ (2 : Nat))
  rw [productRatFin_eq_prod]
  calc
    (∏ l : Fin h, f l) = ∏ l ∈ Finset.univ.erase j, f l :=
      (Finset.prod_erase Finset.univ (f := f) (a := j) (by simp [f])).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro l hl
      simp only [f, if_neg (Finset.mem_erase.mp hl).1]

theorem residueCore_eq {h : Nat} (W : RatPolynomial) (poles : Fin h → Nat)
    (n : Nat) (j : Fin h) :
    residueCore W poles n j = Ref.residue (toPolynomial W) poles n j := by
  unfold residueCore Zeta7Spine.AffineMomentDeterminant.residue
  rw [← toPolynomial_eval, toPolynomial_shift, residueDenominatorCore_eq]

theorem momentInterceptCore_eq {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) (n : Nat) :
    momentInterceptCore W poles n = Ref.momentIntercept (toPolynomial W) poles n := by
  simp only [momentInterceptCore, Zeta7Spine.AffineMomentDeterminant.momentIntercept,
    polynomialMomentCore_eq, quotientMomentCore_eq, sumRatFin_eq_sum,
    residueCore_eq, harmonicSevenCore_eq]

theorem momentSlopeCore_eq {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) (n : Nat) :
    momentSlopeCore W poles n = Ref.momentSlope (toPolynomial W) poles n := by
  simp only [momentSlopeCore, Zeta7Spine.AffineMomentDeterminant.momentSlope,
    sumRatFin_eq_sum, residueCore_eq]

theorem interceptMatrixCore_eq {h : Nat} (W : RatPolynomial) (poles : Fin h → Nat) :
    interceptMatrixCore W poles = Ref.interceptMatrix (toPolynomial W) poles := by
  funext i j
  exact momentInterceptCore_eq W poles (i.val + j.val)

theorem slopeMatrixCore_eq {h : Nat} (W : RatPolynomial) (poles : Fin h → Nat) :
    slopeMatrixCore W poles = Ref.slopeMatrix (toPolynomial W) poles := by
  funext i j
  exact momentSlopeCore_eq W poles (i.val + j.val)

/-- End-to-end equality of the actual finite pencil, with no supplied
intercept/slope equalities and no new research premise. -/
theorem native_pole_moment_determinant_eq {h : Nat} (W : RatPolynomial)
    (poles : Fin h → Nat) :
    toPolynomial (momentDeterminantCore W poles) =
      Ref.momentDeterminant (toPolynomial W) poles := by
  rw [momentDeterminantCore, interceptMatrixCore_eq, slopeMatrixCore_eq]
  exact native_affine_moment_det_eq (toPolynomial W) poles

/-- Every original rational numerator has an exactly matching native pencil. -/
theorem original_pencil_has_native_readout {h : Nat} (W : ℚ[X])
    (poles : Fin h → Nat) :
    ∃ w : RatPolynomial, toPolynomial w = W ∧
      toPolynomial (momentDeterminantCore w poles) = Ref.momentDeterminant W poles := by
  obtain ⟨w, hw⟩ := toPolynomial_surjective W
  exact ⟨w, hw, by rw [native_pole_moment_determinant_eq, hw]⟩

/-- Each multiplication by a monic power has its exact polynomial readout. -/
theorem mulMonicPower_toPolynomial (a : ℚ) (m : Nat) (p : RatPolynomial) :
    toPolynomial (mulMonicPower a m p) =
      (X + C a) ^ m * toPolynomial p := by
  induction m with
  | zero => simp [mulMonicPower]
  | succ m ih =>
      rw [mulMonicPower, toPolynomial_mulAffine, ih, pow_succ]
      simp only [map_one, mul_one]
      ring

private theorem weightFold_toPolynomial (zs : List Nat) (m : Nat)
    (p : RatPolynomial) (hn : zs.Nodup) :
    toPolynomial (zs.foldl
      (fun q a => mulMonicPower ((a : Rat) ^ (2 : Nat)) m q) p) =
      (∏ a ∈ zs.toFinset, (X + C ((a : ℚ) ^ (2 : Nat))) ^ m) *
        toPolynomial p := by
  induction zs generalizing p with
  | nil => simp
  | cons a zs ih =>
      have h := List.nodup_cons.mp hn
      have ha : a ∉ zs.toFinset := by simpa using h.1
      rw [List.foldl_cons, ih _ h.2, mulMonicPower_toPolynomial,
        List.toFinset_cons, Finset.prod_insert ha]
      ring

/-- The concrete numerator generator, not just an existential encoding. -/
theorem weightCore_eq_of_nodup (zs : List Nat) (m : Nat) (hn : zs.Nodup) :
    toPolynomial (weightCore zs m) =
      Zeta7Spine.AffineMomentDeterminant.weightPolynomial zs.toFinset m := by
  unfold weightCore Zeta7Spine.AffineMomentDeterminant.weightPolynomial
  rw [weightFold_toPolynomial _ _ _ hn]
  simp [toPolynomial]

/-- A deterministic sorted enumeration realizes the original finite zero set. -/
theorem weightCore_sorted_eq (s : Finset Nat) (m : Nat) :
    toPolynomial (weightCore (s.sort (· ≤ ·)) m) =
      Zeta7Spine.AffineMomentDeterminant.weightPolynomial s m := by
  rw [weightCore_eq_of_nodup _ _ (Finset.sort_nodup s (· ≤ ·)),
    Finset.sort_toFinset]

/-- Exact readout of the generated native determinant for the original
weight family, including the empty zero set and multiplicity zero. -/
theorem generated_pencil_eq {h : Nat} (s : Finset Nat) (m : Nat)
    (poles : Fin h → Nat) :
    toPolynomial (momentDeterminantCore (weightCore (s.sort (· ≤ ·)) m) poles) =
      Ref.momentDeterminant
        (Zeta7Spine.AffineMomentDeterminant.weightPolynomial s m) poles := by
  rw [native_pole_moment_determinant_eq, weightCore_sorted_eq]

end Zeta7Spine.NativePoleMomentCompatibility
