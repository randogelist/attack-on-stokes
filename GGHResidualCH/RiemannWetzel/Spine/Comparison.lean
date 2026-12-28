import RiemannWetzel.Spine.Circle

/-!
BX06. Take norms in the paired reference product before forming the quotient.
The dominated product argument permits a different configuration at each radius.
-/
noncomputable section
namespace RiemannWetzel.Spectrum
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000

def w (D : Spectrum) (i : ℕ) : ℂ := (D.δ i : ℂ) + (D.g i : ℂ) * Complex.I

def width (D : Spectrum) (r : ℝ) (i : ℕ) : ℝ := ‖(D.w i)^2 - (r : ℂ)^2‖

def quotient (D : Spectrum) (b : Config) (r : ℝ) (i : ℕ) : ℝ :=
  (r^2 + b i) / D.width r i

/-- Construction on the actual paired ξ divisor is an explicit obligation. -/
def XiExpansion (D : Spectrum) : Prop :=
  ∃ (k : ℕ) (C : ℂ), AffinePairedExpansion xi D.w k C

variable {D : Spectrum} {b : Config} {r : ℝ}

theorem w_norm (D : Spectrum) (i : ℕ) : ‖D.w i‖ ^ 2 = D.den i := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [w, den, a, pow_two, add_comm]

theorem w_ne (D : Spectrum) (i : ℕ) : D.w i ≠ 0 := by
  have hp := D.den_pos i
  rw [← D.w_norm i] at hp
  exact fun h => by simp [h] at hp

theorem width_bounds (D : Spectrum) (r : ℝ) (i : ℕ) :
    r^2 + D.a i - 1/4 ≤ D.width r i ∧ D.width r i ≤ r^2 + D.a i + 1/4 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (D.strip i)
  have hd : (D.δ i)^2 ≤ 1/4 := by nlinarith
  constructor
  · have hh := (neg_le_abs ((D.w i)^2 - (r : ℂ)^2).re).trans
      (Complex.abs_re_le_norm _)
    have he : ((D.w i)^2 - (r : ℂ)^2).re = (D.δ i)^2 - (D.g i)^2 - r^2 := by
      simp [w, pow_two, Complex.mul_re]
    rw [he] at hh
    unfold width a
    linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_pow, D.w_norm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold den
    linarith

theorem width_pos (D : Spectrum) (hr : 1 ≤ r) (i : ℕ) : 0 < D.width r i := by
  nlinarith [(D.width_bounds r i).1, D.a_pos i]

theorem quotient_estimate (hb : D.Box b) (hr : 1 ≤ r) (i : ℕ) :
    ‖D.quotient b r i - 1‖ ≤ 2 * (r^2 + D.a i)⁻¹ := by
  obtain ⟨hl,hu⟩ := D.width_bounds r i
  have hp := D.width_pos hr i
  have ha := D.a_pos i
  have hx : 0 < r^2 + D.a i := by positivity
  have hab : |r^2 + b i - D.width r i| ≤ 5/4 :=
    abs_le.mpr ⟨by linarith [(hb i).1], by linarith [(hb i).2.1]⟩
  rw [quotient, div_sub_one hp.ne', Real.norm_eq_abs, abs_div, abs_of_pos hp, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ hp hx).mpr
  exact (mul_le_mul_of_nonneg_right hab hx.le).trans (by nlinarith)

theorem quotient_majorant (hb : D.Box b) (hr : 1 ≤ r) (i : ℕ) :
    ‖D.quotient b r i - 1‖ ≤ 2 * (D.a i)⁻¹ := by
  apply (quotient_estimate hb hr i).trans
  have ha : D.a i ≤ r^2 + D.a i := le_add_of_nonneg_left (sq_nonneg r)
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa only [one_div] using one_div_le_one_div_of_le (D.a_pos i) ha

private lemma one_add_diff (x : ℝ) : 1 + (x - 1) = x := by ring

theorem quotient_tendsto {B : ℝ → Config} (hB : ∀ r, D.Box (B r)) :
    Tendsto (fun r : ℝ => ∏' i, D.quotient (B r) r i) atTop (𝓝 1) := by
  have hs : Summable (fun i => 2 * (D.a i)⁻¹) := D.summable.mul_left _
  have ht (i : ℕ) : Tendsto (fun r : ℝ => D.quotient (B r) r i - 1) atTop (𝓝 0) := by
    have hg : Tendsto (fun r : ℝ => r^2 + D.a i) atTop atTop := by
      refine tendsto_atTop.2 fun u => ?_
      filter_upwards [eventually_ge_atTop u, eventually_ge_atTop (1 : ℝ)] with r h h'
      nlinarith [D.a_pos i]
    have hz : Tendsto (fun r : ℝ => 2 * (r^2 + D.a i)⁻¹) atTop (𝓝 0) := by
      simpa using hg.inv_tendsto_atTop.const_mul (2 : ℝ)
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    exact quotient_estimate (hB r) hr i
  have he := tendsto_tprod_one_add_of_dominated_convergence
    (f := fun r i => D.quotient (B r) r i - 1) (g := fun _ => (0 : ℝ)) hs ht
    ((eventually_ge_atTop (1 : ℝ)).mono fun r hr => quotient_majorant (hB r) hr)
  simpa only [one_add_diff, add_zero, tprod_one] using he

theorem pair_convergence (D : Spectrum) (r : ℝ) :
    HasProd (fun i => 1 - (r : ℂ)^2 / (D.w i)^2) (pairedFactors D.w r) := by
  have hs : Summable (fun i => ‖-((r : ℂ)^2 / (D.w i)^2)‖) := by
    apply (D.summable.mul_left (‖(r : ℂ)‖ ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    rw [norm_neg, norm_div, norm_pow, norm_pow, D.w_norm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (D.a_pos i)
      (le_add_of_nonneg_right (sq_nonneg _))
  simpa only [sub_eq_add_neg, pairedFactors] using
    (multipliable_one_add_of_summable (f := fun i => -((r : ℂ)^2 / (D.w i)^2)) hs).hasProd

theorem factor_ratio (D : Spectrum) (b : Config) (hr : 1 ≤ r) (i : ℕ) :
    D.factor b (half + (r : ℂ)) i =
      ((D.quotient b r i * ‖1 - (r : ℂ)^2 / (D.w i)^2‖ : ℝ) : ℂ) := by
  have he : ‖1 - (r : ℂ)^2 / (D.w i)^2‖ = D.width r i / D.den i := by
    rw [width, ← div_self (pow_ne_zero 2 (D.w_ne i)), ← sub_div, norm_div,
      norm_pow, D.w_norm]
  have hq : D.quotient b r i * (D.width r i / D.den i) = (r^2 + b i) / D.den i := by
    unfold quotient
    field_simp [(D.width_pos hr i).ne', (D.den_pos i).ne']
  rw [he, hq, factor, add_sub_cancel_left, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_pow]

private lemma norm_xi_cast (x : ℝ) : (‖xi (x : ℂ)‖ : ℂ) = xi (x : ℂ) := by
  conv_lhs => rw [xi_real x, Complex.norm_of_nonneg (xi_real_pos x).le]
  exact (xi_real x).symm

theorem ray_quotient (hx : D.XiExpansion) (hb : D.Box b) (hr : 1 ≤ r) :
    D.curve b (half + (r : ℂ)) / xi (half + (r : ℂ)) =
      ((∏' i, D.quotient b r i : ℝ) : ℂ) := by
  obtain ⟨k,C,hx⟩ := hx
  have hs : Summable (fun i => 2 * (D.a i)⁻¹) := D.summable.mul_left _
  have hq : Multipliable (D.quotient b r) := by
    simpa only [one_add_diff] using
      (multipliable_one_add_of_summable (f := fun i => D.quotient b r i - 1)
        (hs.of_nonneg_of_le (fun _ => norm_nonneg _) (quotient_majorant hb hr)))
  have hp := (hq.hasProd.mul (D.pair_convergence r).norm).map
    Complex.ofRealHom Complex.continuous_ofReal
  have he : (∏' i, D.factor b (half + (r : ℂ)) i) =
      (((∏' i, D.quotient b r i) * ‖pairedFactors D.w r‖ : ℝ) : ℂ) :=
    (tprod_congr (D.factor_ratio b hr)).trans hp.tprod_eq
  have hc : half + (r : ℂ) = ((1/2 + r : ℝ) : ℂ) := by simp [half]
  have hn : xi (half + (r : ℂ)) ≠ 0 := by rw [hc]; exact xi_real_nonzero _
  have h₀ : (‖xi half‖ : ℂ) = xi half := by
    simpa [half] using norm_xi_cast (1/2)
  have he' : xi (half + (r : ℂ)) = xi half * (‖pairedFactors D.w r‖ : ℂ) := by
    have hh : (‖xi (half + (r : ℂ))‖ : ℂ) = xi (half + (r : ℂ)) := by
      rw [hc]; exact norm_xi_cast _
    conv_lhs => rw [← hh, xi_centered_product hx, norm_mul, Complex.ofReal_mul, h₀]
  apply (div_eq_iff hn).mpr
  rw [curve, he, Complex.ofReal_mul, he']
  ring

theorem uniform_ray (hx : D.XiExpansion) {B : ℝ → Config} (hB : ∀ r, D.Box (B r)) :
    Tendsto (fun r : ℝ => D.curve (B r) (half + (r : ℂ)) / xi (half + (r : ℂ)))
      atTop (𝓝 1) := by
  have hh : Tendsto (fun r : ℝ => ((∏' i, D.quotient (B r) r i : ℝ) : ℂ))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto 1).comp (quotient_tendsto hB)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  exact (ray_quotient hx (hB r) hr).symm

theorem bx06 (hx : D.XiExpansion) (hb : D.Box b) : Normalized (D.curve b) := by
  have ht : Tendsto (fun x : ℝ => x - 1/2) atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [eventually_ge_atTop (u + 1/2)] with x hx'
    linarith
  apply ((uniform_ray hx (B := fun _ => b) (fun _ => hb)).comp ht).congr'
  refine Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply, show half + ((x - 1/2 : ℝ) : ℂ) = (x : ℂ) by
    push_cast; unfold half; ring]

end RiemannWetzel.Spectrum
end
