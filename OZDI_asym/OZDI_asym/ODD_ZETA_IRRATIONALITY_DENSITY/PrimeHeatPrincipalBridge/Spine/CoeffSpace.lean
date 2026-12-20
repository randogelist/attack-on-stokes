import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.Model
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Complex coefficient space for the principal Gram model

The standard Hilbert sum gives both the coefficient norm and the
pairwise series. The Gram identity uses real coefficients in `combine`.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

abbrev CoeffSpace : Type := lp (fun _ : ℕ => ℂ) 2

def ofSequence (c : ℕ → ℂ) (h : Summable (fun n => ‖c n‖^2)) : CoeffSpace :=
  ⟨c, by
    change Memℓp (E := fun _ : ℕ => ℂ) c 2
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h⟩

@[simp] theorem ofSequence_apply (c : ℕ → ℂ) (h : Summable (fun n => ‖c n‖^2))
    (k : ℕ) : ofSequence c h k = c k := rfl

theorem coeff_norm (v : CoeffSpace) :
    HasSum (fun n => ‖v n‖^2) (‖v‖^2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.hasSum_norm (p := 2) (by norm_num) v)

theorem coeff_combine {d : ℕ} (U : Fin d → CoeffSpace) (q : Fin d → ℝ) (k : ℕ) :
    combine U q k = ∑ i, (q i : ℂ) * U i k := by
  simp only [combine, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]

theorem coeff_inner (u v : CoeffSpace) :
    HasSum (fun n => (star (u n) * v n).re) (inner ℂ u v).re := by
  have he (x y : ℂ) : inner ℂ x y = star x * y := RCLike.inner_apply' x y
  simpa only [he] using Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) u v)

theorem coeff_gram {d : ℕ} {U : Fin d → CoeffSpace}
    (hg : ∀ i j, (inner ℂ (U i) (U j)).re = finiteGramX d i j) (q : Fin d → ℝ) :
    ‖combine U q‖^2 = gramForm (finiteGramX d) q q := by
  calc
    ‖combine U q‖^2 = (inner ℂ (combine U q) (combine U q)).re :=
      (inner_self_eq_norm_sq (𝕜 := ℂ) (combine U q)).symm
    _ = gramForm (finiteGramX d) q q := by
      unfold combine gramForm
      rw [sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hg i j]
      ring

end PrimeRadialHeatIsometry.PrincipalBridge

end
