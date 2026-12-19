import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProfile
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Resolving the square of a twisted moment into ordered pairs

The off-diagonal term keeps the signs of the real parts. Absolute
summability here is for a single k, before the energy sum in k.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open scoped ComplexConjugate LSeries.notation ArithmeticFunction.Moebius

def distinctPair (f : ℕ → ℂ) (p : ℕ × ℕ) : ℝ :=
  if p.1 = p.2 then 0 else (f p.1 * conj (f p.2)).re

private theorem diag_inj : Function.Injective (fun n : ℕ => (n,n)) :=
  fun _ _ h => congrArg Prod.fst h

theorem square_summable {f : ℕ → ℂ} (h : Summable f) :
    Summable (fun n => ‖f n‖ ^ 2) := by
  have hh := h.norm.mul_of_nonneg h.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  simpa only [Function.comp_def, pow_two] using hh.comp_injective diag_inj

theorem distinctPair_sum {f : ℕ → ℂ} {z : ℂ} (h : HasSum f z) :
    HasSum (distinctPair f) (‖z‖ ^ 2 - ∑' n, ‖f n‖ ^ 2) := by
  have hc := Complex.hasSum_conj'.mpr h
  have ha := Complex.hasSum_re (h.mul hc
    (summable_mul_of_summable_norm h.summable.norm hc.summable.norm))
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq] at ha
  let d (p : ℕ × ℕ) := if p.1 = p.2 then ‖f p.1‖ ^ 2 else 0
  have hd : HasSum d (∑' n, ‖f n‖ ^ 2) := by
    refine (diag_inj.hasSum_iff (f := d) ?_).mp ?_
    · rintro ⟨i,j⟩ hne
      have hij : i ≠ j := by rintro rfl; exact hne ⟨i, rfl⟩
      exact if_neg hij
    · simpa only [d, Function.comp_def, if_true] using (square_summable h.summable).hasSum
  refine (ha.sub hd).congr_fun ?_
  rintro ⟨i,j⟩
  by_cases e : i = j
  · subst j
    simp only [d, distinctPair, if_true, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, sub_self]
  · simp only [d, distinctPair, if_neg e, sub_zero]

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

def weightedTwist (k n : ℕ) : ℂ :=
  (probability k n : ℂ) * ((↗χ * ↗μ) (n+1))

theorem weightedTwist_le (k n : ℕ) : ‖weightedTwist χ k n‖ ≤ probability k n := by
  have hm : ‖(μ (n+1) : ℂ)‖ ≤ 1 := by
    norm_cast
    exact ArithmeticFunction.abs_moebius_le_one
  rw [weightedTwist, norm_mul, Complex.norm_of_nonneg (probability_nonneg k n),
    Pi.mul_apply, norm_mul]
  exact mul_le_of_le_one_right (probability_nonneg k n)
    ((mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one (n+1))).trans hm)

def selfTerm (k : ℕ) : ℝ :=
  (∑' n, ‖weightedTwist χ k n‖ ^ 2) / Real.sqrt ((k:ℝ)+1)

def crossTerm (k : ℕ) : ℝ :=
  (∑' p, distinctPair (weightedTwist χ k) p) / Real.sqrt ((k:ℝ)+1)

theorem crossTerm_eq (k : ℕ) :
    crossTerm χ k = relativeTerm (delta (samples χ.LFunction)) k - selfTerm χ k := by
  have h : HasSum (weightedTwist χ k) (delta (samples χ.LFunction) k / (major k : ℂ)) :=
    twisted_average χ k
  rw [crossTerm, (distinctPair_sum h).tsum_eq, norm_div,
    Complex.norm_of_nonneg (major_pos k).le, sub_div]
  rfl

#print axioms distinctPair_sum
#print axioms crossTerm_eq

end Secondgen.Admission.OddURH

end
