import BKQRH_OZI.Spine.Vaughan

/-!
The short block in Vaughan's formula is negligible for any sublinear
cutoff. The remaining two sums combine the Type I terms and collect the
Type II term separately. Their cancellation remains a proof obligation.
-/

noncomputable section
namespace BKQ
open ArithmeticFunction hiding log id
open Filter
open scoped ArithmeticFunction Chebyshev Topology
set_option autoImplicit false

theorem shortMangoldt_bound (Q : Polynomial ℝ) (X V : ℕ) :
    ‖twistMap Q X (arithCut V Λ)‖ ≤ (Real.log 4 + 4) * ((V : ℝ) / X) := by
  change ‖(∑ n ∈ Finset.Icc 0 X, ((arithCut V Λ) n : ℂ) *
    phaseChar 1 (Q.eval (n : ℝ))) / (X : ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_natCast, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  have h1 (n : ℕ) : ‖phaseChar 1 (Q.eval (n : ℝ))‖ = 1 := by
    unfold phaseChar
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 (n : ℕ) : ‖((arithCut V Λ) n : ℂ)‖ = if n ≤ V then Λ n else 0 := by
    change ‖((if n ≤ V then Λ n else 0 : ℝ) : ℂ)‖ = _
    apply Complex.norm_of_nonneg
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  simp only [norm_mul, h1, mul_one, h2]
  rw [← Finset.sum_filter]
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg V))
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
  intro n hn
  exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_filter.mp hn).2⟩

theorem shortMangoldt_zero (Q : ℕ → Polynomial ℝ) (V : ℕ → ℕ)
    (hv : Tendsto (fun X => (V X : ℝ) / X) atTop (𝓝 0)) :
    Tendsto (fun X => twistMap (Q X) X (arithCut (V X) Λ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := hv.const_mul (Real.log 4 + 4)
  rw [mul_zero] at h
  exact squeeze_zero (fun _ => norm_nonneg _) (fun X => shortMangoldt_bound (Q X) X (V X)) h

def vaughanI (Q : Polynomial ℝ) (X U V : ℕ) : ℂ :=
  let A := arithCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  twistMap Q X (A * ArithmeticFunction.log) -
    twistMap Q X (A * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * arithCut V Λ)

def vaughanII (Q : Polynomial ℝ) (X U V : ℕ) : ℂ :=
  let A := arithCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  twistMap Q X (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - A) *
    (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * (Λ - arithCut V Λ))

theorem mangoldt_limit_of_vaughan (Q : Polynomial ℝ) (U V : ℕ → ℕ)
    (hv : Tendsto (fun X => (V X : ℝ) / X) atTop (𝓝 0))
    (hI : Tendsto (fun X => vaughanI Q X (U X) (V X)) atTop (𝓝 0))
    (hII : Tendsto (fun X => vaughanII Q X (U X) (V X)) atTop (𝓝 0)) :
    Tendsto (twistedMangoldt Q) atTop (𝓝 0) := by
  have hs := (hI.add (shortMangoldt_zero (fun _ => Q) V hv)).add hII
  rw [add_zero, add_zero] at hs
  apply hs.congr'
  filter_upwards with X
  exact (twisted_vaughan Q X (U X) (V X)).symm

theorem mangoldtPolynomialWeyl_of_vaughan (U V : ℕ → ℕ)
    (hv : Tendsto (fun X => (V X : ℝ) / X) atTop (𝓝 0))
    (hI : ∀ Q : Polynomial ℝ, 0 < Q.natDegree → Irrational Q.leadingCoeff →
      Tendsto (fun X => vaughanI Q X (U X) (V X)) atTop (𝓝 0))
    (hII : ∀ Q : Polynomial ℝ, 0 < Q.natDegree → Irrational Q.leadingCoeff →
      Tendsto (fun X => vaughanII Q X (U X) (V X)) atTop (𝓝 0)) :
    MangoldtPolynomialWeyl := by
  intro Q hd ha
  exact mangoldt_limit_of_vaughan Q U V hv (hI Q hd ha) (hII Q hd ha)

def vaughanCut (δ : ℝ) (X : ℕ) : ℕ := ⌊(X : ℝ) ^ δ⌋₊

theorem vaughanCut_sublinear {δ : ℝ} (hδ : δ < 1) :
    Tendsto (fun X => (vaughanCut δ X : ℝ) / X) atTop (𝓝 0) := by
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(1 - δ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hδ)).comp tendsto_natCast_atTop_atTop
  refine squeeze_zero (fun X => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ ht
  intro X
  have hp : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
  rw [show -(1 - δ) = δ - 1 by ring, Real.rpow_sub_one' hp (sub_ne_zero.mpr hδ.ne)]
  exact div_le_div_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hp δ)) hp

/-- Both grouped estimates are required. The short term is already controlled. -/
theorem mangoldtPolynomialWeyl_of_power_cuts (γ δ : ℝ) (hδ : δ < 1)
    (h : ∀ Q : Polynomial ℝ, 0 < Q.natDegree → Irrational Q.leadingCoeff →
      Tendsto (fun X => vaughanI Q X (vaughanCut γ X) (vaughanCut δ X)) atTop (𝓝 0) ∧
      Tendsto (fun X => vaughanII Q X (vaughanCut γ X) (vaughanCut δ X)) atTop (𝓝 0)) :
    MangoldtPolynomialWeyl :=
  mangoldtPolynomialWeyl_of_vaughan (vaughanCut γ) (vaughanCut δ) (vaughanCut_sublinear hδ)
    (fun Q hd ha => (h Q hd ha).1) (fun Q hd ha => (h Q hd ha).2)

end BKQ
end
