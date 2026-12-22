import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandPrimitive
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandSlope
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandPolynomial

/-!
# Reflection at a single real shift

The coordinate z is ρ − 1/2. The index D.Root counts distinct roots, and
D.mass is their actual analytic order. The parameter a is a real number
independent of the family member. We require only 1/2 < a.
Adapted from URHWXGrandReflection in the same project.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open scoped ComplexConjugate

variable {H : ℂ → ℂ} {ε : ℂ}

private theorem rr_diff_phase (h : ∀ z, H (mirror z) = ε * star (H z)) (z : ℂ) :
    deriv H (mirror z) = -ε * star (deriv H z) := by
  have he : (fun t => H (-t)) = (fun t => ε * (conj ∘ H ∘ conj) t) := by
    funext t
    simpa [mirror_eq] using h (conj t)
  have hd := congrArg (fun f : ℂ → ℂ => deriv f (conj z)) he
  change deriv (fun t => H (-t)) (conj z) =
    deriv (fun t => ε * (conj ∘ H ∘ conj) t) (conj z) at hd
  rw [deriv_comp_neg, deriv_const_mul_field, deriv_conj_conj] at hd
  simpa only [mirror_eq, Complex.star_def, Function.comp_apply, starRingEnd_self_apply,
    neg_mul, neg_neg] using congrArg Neg.neg hd

namespace Completion

variable {Z : ℂ → Prop} (D : Completion Z)

/-- Real logarithmic derivative in centered coordinates. -/
def rrFull (a : ℝ) : ℝ := (deriv D.H (a : ℂ) / D.H (a : ℂ)).re

/-- Each zero contributes its analytic multiplicity times a Poisson kernel. -/
def rrPole (a : ℝ) (i : D.Root) : ℝ :=
  (D.mass i : ℝ) * ((a - i.val.re) / ((a - i.val.re)^2 + i.val.im^2))

def rrPair (a : ℝ) (i : D.Root) : ℝ :=
  (D.mass i : ℝ) * balanced a i.val

theorem rr_pos (a : ℝ) (ha : 1/2 < a) (i : D.Root) : 0 < D.rrPole a i := by
  have hm : 0 < D.mass i := (D.order_pos i.val).mp i.property
  have hx : 0 < a - i.val.re := sub_pos.mpr ((D.strip i.val i.property).trans_lt ha)
  unfold rrPole
  exact mul_pos (by exact_mod_cast hm)
    (div_pos hx (add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg _)))

theorem rr_ne (a : ℝ) (ha : 1/2 < a) : D.H (a : ℂ) ≠ 0 := by
  intro hz
  exact ha.not_ge (D.strip _ hz)

theorem rr_neg_ne (a : ℝ) (ha : 1/2 < a) : D.H (-(a : ℂ)) ≠ 0 := by
  intro hz
  have hf := D.fe.reflect hz
  rw [← mirror_real, mirror_mirror] at hf
  exact D.rr_ne a ha hf

theorem rr_opposite (a : ℝ) :
    (deriv D.H (-(a : ℂ)) / D.H (-(a : ℂ))).re = -D.rrFull a := by
  obtain ⟨ε, hε, he⟩ := D.fe
  have hn : ε ≠ 0 := norm_ne_zero_iff.mp (ne_of_eq_of_ne hε one_ne_zero)
  rw [← mirror_real, rr_diff_phase he, he, neg_mul, neg_div, mul_div_mul_left _ _ hn]
  simp only [Complex.star_def, ← map_div₀, Complex.neg_re, Complex.conj_re, rrFull]

theorem rr_twice (a : ℝ) (i : D.Root) :
    D.rrPole a i + D.rrPole a (D.flip i) = 2 * D.rrPair a i := by
  have hf : (D.flip i).val = mirror i.val := rfl
  have he : -a - i.val.re = -(a - -i.val.re) := by ring
  simp only [rrPole, rrPair, D.mass_flip, hf, mirror, balanced, one_div, Complex.inv_re,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_sub, he, neg_mul_neg, neg_div, sq]
  ring

theorem rr_pair_nonneg (a : ℝ) (ha : 1/2 < a) (i : D.Root) : 0 ≤ D.rrPair a i := by
  linarith only [D.rr_twice a i, D.rr_pos a ha i, D.rr_pos a ha (D.flip i)]

/-- Unpair after convergence, using the multiplicity-preserving involution. -/
theorem rr_of_pairs (a : ℝ) (ha : 1/2 < a) (h : HasSum (D.rrPair a) (D.rrFull a)) :
    HasSum (D.rrPole a) (D.rrFull a) := by
  have hs : HasSum (fun i => D.rrPole a i + D.rrPole a (D.flip i)) (2 * D.rrFull a) :=
    (h.mul_left 2).congr_fun (D.rr_twice a)
  have hp : Summable (D.rrPole a) :=
    Summable.of_nonneg_of_le (fun i => (D.rr_pos a ha i).le)
      (fun i => le_add_of_nonneg_right (D.rr_pos a ha (D.flip i)).le) hs.summable
  have ht := hp.hasSum.add ((D.flip.hasSum_iff).mpr hp.hasSum)
  have he := hs.unique ht
  have eq : ∑' i, D.rrPole a i = D.rrFull a := by linarith
  rw [← eq]
  exact hp.hasSum

end Completion

end Secondgen.Admission.OddURH.GrandReadout
end
