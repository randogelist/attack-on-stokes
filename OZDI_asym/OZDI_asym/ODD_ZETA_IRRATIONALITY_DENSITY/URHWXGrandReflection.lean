import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandSeries
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Reflection in the full reading

Subtract the logarithmic derivatives at opposite anchors before passing to
a sum. The functional equation determines both the sign on derivatives
and the multiplicities of reflected zeros. No pairing by ordinate alone
would justify that second step.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open scoped ComplexConjugate

theorem mirror_eq (z : ℂ) : mirror z = -conj z := by
  apply Complex.ext <;> simp [mirror]

@[simp] theorem mirror_mirror (z : ℂ) : mirror (mirror z) = z := by
  simp [mirror_eq]

@[simp] theorem mirror_real (b : ℝ) : mirror b = -(b : ℂ) := by
  simp [mirror_eq]

variable {H : ℂ → ℂ} {ε : ℂ}

private theorem diff_phase (h : ∀ z, H (mirror z) = ε * star (H z)) (z : ℂ) :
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

theorem FunctionalEquation.deriv (h : FunctionalEquation H) : FunctionalEquation (_root_.deriv H) := by
  obtain ⟨ε, hε, he⟩ := h
  exact ⟨-ε, by rw [norm_neg, hε], diff_phase he⟩

theorem FunctionalEquation.iterate (h : FunctionalEquation H) (n : ℕ) :
    FunctionalEquation (iteratedDeriv n H) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- The order on the right is the order of the same analytic function. -/
theorem FunctionalEquation.order_eq (h : FunctionalEquation H) (ha : Differentiable ℂ H)
    (z : ℂ) : analyticOrderNatAt H (mirror z) = analyticOrderNatAt H z := by
  have mono (x : ℂ) : analyticOrderAt H x ≤ analyticOrderAt H (mirror x) := by
    apply ENat.forall_natCast_le_iff_le.mp
    intro n hn
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha.analyticAt x)] at hn
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha.analyticAt (mirror x))]
    exact fun k hk => (h.iterate k).reflect (hn k hk)
  have he : analyticOrderAt H (mirror z) = analyticOrderAt H z :=
    le_antisymm (by simpa using mono (mirror z)) (mono z)
  exact congrArg ENat.toNat he

/-- The paired term has inverse-square decay at infinity. -/
def balanced (b : ℝ) (z : ℂ) : ℝ :=
  ((1 / ((b : ℂ) - z)).re - (1 / (-(b : ℂ) - z)).re) / 2

namespace Completion

variable {Z : ℂ → Prop} (D : Completion Z)

theorem neg_anchor_nonzero (j : ℕ) : D.H (-(oddAnchor j : ℂ)) ≠ 0 := by
  intro he
  have hf := D.fe.reflect he
  rw [← mirror_real, mirror_mirror] at hf
  exact D.anchor_nonzero j hf

theorem opposite (j : ℕ) :
    (deriv D.H (-(oddAnchor j : ℂ)) / D.H (-(oddAnchor j : ℂ))).re = -D.full j := by
  obtain ⟨ε, hε, he⟩ := D.fe
  have hn : ε ≠ 0 := norm_ne_zero_iff.mp (ne_of_eq_of_ne hε one_ne_zero)
  rw [← mirror_real, diff_phase he, he, neg_mul, neg_div, mul_div_mul_left _ _ hn]
  simp only [Complex.star_def, ← map_div₀, Complex.neg_re, Complex.conj_re, full]

def flip : D.Root ≃ D.Root where
  toFun i := ⟨mirror i.val, D.fe.reflect i.property⟩
  invFun i := ⟨mirror i.val, D.fe.reflect i.property⟩
  left_inv i := Subtype.ext (mirror_mirror i.val)
  right_inv i := Subtype.ext (mirror_mirror i.val)

theorem mass_flip (i : D.Root) : D.mass (D.flip i) = D.mass i :=
  D.fe.order_eq D.entire i.val

def pair (j : ℕ) (i : D.Root) : ℝ := (D.mass i : ℝ) * balanced (oddAnchor j) i.val

theorem pair_twice (j : ℕ) (i : D.Root) :
    D.pole j i + D.pole j (D.flip i) = 2 * D.pair j i := by
  have hf : (D.flip i).val = mirror i.val := rfl
  have he : -oddAnchor j - i.val.re = -(oddAnchor j - -i.val.re) := by ring
  simp only [pole, pair, D.mass_flip, hf, mirror, balanced, one_div, Complex.inv_re,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_sub, he, neg_mul_neg, neg_div, sq]
  ring

theorem pole_nonneg (j : ℕ) (i : D.Root) : 0 ≤ D.pole j i := by
  rw [D.split_pole]
  exact add_nonneg (D.off_nonneg j i) (D.critical_nonneg j i)

theorem pair_nonneg (j : ℕ) (i : D.Root) : 0 ≤ D.pair j i := by
  linarith only [D.pair_twice j i, D.pole_nonneg j i, D.pole_nonneg j (D.flip i)]

theorem full_of_pairs (h : ∀ j, HasSum (D.pair j) (D.full j)) : D.FullExpansion := by
  intro j
  have hs : HasSum (fun i => D.pole j i + D.pole j (D.flip i)) (2 * D.full j) :=
    ((h j).mul_left 2).congr_fun (D.pair_twice j)
  have hp : Summable (D.pole j) :=
    Summable.of_nonneg_of_le (D.pole_nonneg j)
      (fun i => le_add_of_nonneg_right (D.pole_nonneg j (D.flip i))) hs.summable
  have ht := hp.hasSum.add ((D.flip.hasSum_iff).mpr hp.hasSum)
  have he := hs.unique ht
  have eq : ∑' i, D.pole j i = D.full j := by linarith
  rw [← eq]
  exact hp.hasSum

end Completion

end Secondgen.Admission.OddURH.GrandReadout

end
