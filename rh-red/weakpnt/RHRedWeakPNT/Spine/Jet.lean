import RHRedWeakPNT.Spine.Phase

/-! Cauchy estimates for the amplitude of the vertical Perron integral.
We keep the factor 1/‖line x t‖ in the derivative estimates. The two
endpoints therefore have an additional factor of 1/T at every order. -/

noncomputable section
namespace RHRedWeakPNT
open DirichletCharacter

def amp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  -(deriv χ.LFunction s / χ.LFunction s) / s

private theorem analytic_amp {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hv : χ.LFunction s ≠ 0) (hs : s ≠ 0) :
    AnalyticAt ℂ (amp χ) s := by
  have h := (differentiable_LFunction hχ).analyticAt s
  have hi : AnalyticAt ℂ (fun z : ℂ => z) s := analyticAt_id
  exact (h.deriv.div h hv).neg.div hi hs

private theorem right_of_one {x : ℝ} (hx : 1 < x) (t : ℝ) :
    1 < (line x t).re := by
  rw [line, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero, add_zero]
  exact lt_add_of_pos_right _ (one_div_pos.mpr (Real.log_pos hx))

private theorem jet_budget {j J : ℕ} {R Z : ℝ} (hj : j ≤ J) (hR : 1 ≤ R)
    (hf : (J.factorial : ℝ) ≤ R) (hZ : 0 ≤ Z) :
    (j.factorial : ℝ) * (R ^ 17 / Z) / ((R ^ 16)⁻¹) ^ j ≤ R ^ (18 + 16 * J) / Z := by
  have hfj : (j.factorial : ℝ) ≤ R := (Nat.cast_le.mpr (Nat.factorial_le hj)).trans hf
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  rw [inv_pow, div_inv_eq_mul, ← mul_div_assoc, div_mul_eq_mul_div, ← pow_mul R 16 j]
  refine div_le_div_of_nonneg_right ?_ hZ
  calc
    _ ≤ R * R ^ 17 * R ^ (16 * J) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfj (by positivity))
        (pow_le_pow_right₀ hR (Nat.mul_le_mul_left 16 hj)) (by positivity) (by positivity)
    _ = _ := by rw [pow_add R 18 (16 * J), ← pow_succ' R 17]

/-- At each order, differentiate in the real ordinate by multiplying
the complex derivative by I. Analyticity on the full vertical line is
unconditional. Quantitative control is required only on the short discs. -/
theorem jets {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ^ 2 ≠ 1)
    (x T R : ℝ) (J : ℕ) (hx : 1 < x) (hT : 1 ≤ T) (hR : 4 ≤ R)
    (hf : (J.factorial : ℝ) ≤ R) (hL : R ^ (18 + 16 * J) ≤ Real.log x)
    (hd : ∀ t ∈ Set.Icc (-T) T, ∀ w ∈ Metric.closedBall (line x t) ((R ^ 16)⁻¹),
      χ.LFunction w ≠ 0 ∧ ‖amp χ w‖ ≤ R ^ 17 / ‖line x t‖) :
    ∃ F : ℕ → ℝ → ℂ, F 0 = (fun t => amp χ (line x t)) ∧
      (∀ j : ℕ, ∀ t : ℝ, HasDerivAt (F j) (F (j + 1) t) t) ∧
      (∀ j ≤ J, ∀ t ∈ Set.Icc (-T) T, ‖F j t‖ ≤ Real.log x) ∧
      (∀ j ≤ J, ‖F j T‖ ≤ Real.log x / T ∧ ‖F j (-T)‖ ≤ Real.log x / T) := by
  have hn : χ ≠ 1 := by
    intro he
    exact hχ (by rw [he, one_pow])
  have hR1 : 1 ≤ R := by linarith
  have hR0 := zero_lt_one.trans_le hR1
  have hr : 0 < (R ^ 16)⁻¹ := by positivity
  have hr1 : (R ^ 16)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hR1)
  have ht0 := zero_lt_one.trans_le hT
  have hlog := Real.log_pos hx
  have hnorm (t : ℝ) : 1 < ‖line x t‖ :=
    (right_of_one hx t).trans_le (Complex.re_le_norm _)
  let F : ℕ → ℝ → ℂ := fun j t => Complex.I ^ j * iteratedDeriv j (amp χ) (line x t)
  have hjet (j : ℕ) (hj : j ≤ J) (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
      ‖F j t‖ ≤ Real.log x / ‖line x t‖ := by
    have hc : DifferentiableOn ℂ (amp χ) (Metric.closedBall (line x t) ((R ^ 16)⁻¹)) := by
      intro w hw
      have hw0 : w ≠ 0 := by
        intro he
        rw [he, Metric.mem_closedBall, dist_zero_left] at hw
        exact (hnorm t).not_ge (hw.trans hr1)
      exact (analytic_amp hn (hd t ht w hw).1 hw0).differentiableAt.differentiableWithinAt
    have hb : ∀ w ∈ Metric.sphere (line x t) ((R ^ 16)⁻¹),
        ‖amp χ w‖ ≤ R ^ 17 / ‖line x t‖ :=
      fun w hw => (hd t ht w (Metric.mem_closedBall.mpr (Metric.mem_sphere.mp hw).le)).2
    simp only [F, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
      (hc.diffContOnCl_ball (Set.Subset.refl _)) hb).trans
      ((jet_budget hj hR1 hf (norm_nonneg _)).trans (div_le_div_of_nonneg_right hL (norm_nonneg _)))
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · funext t
    simp only [F, pow_zero, one_mul, iteratedDeriv_zero]
  · intro j t
    have hv := χ.LFunction_ne_zero_of_one_le_re (Or.inl hn) (right_of_one hx t).le
    have hne : line x t ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (hnorm t))
    have ha : AnalyticAt ℂ (iteratedDeriv j (amp χ)) (line x t) := by
      rw [iteratedDeriv_eq_iterate]
      exact (analytic_amp hn hv hne).iterated_deriv j
    let c : ℂ := ((1 + 1 / Real.log x : ℝ) : ℂ)
    have hline : HasDerivAt (fun z : ℂ => c + z * Complex.I) Complex.I (t : ℂ) := by
      simpa only [one_mul] using
        (((hasDerivAt_id' (t : ℂ)).mul_const Complex.I).const_add c)
    have hcomp : HasDerivAt (fun z : ℂ => iteratedDeriv j (amp χ) (c + z * Complex.I))
        (deriv (iteratedDeriv j (amp χ)) (line x t) * Complex.I) (t : ℂ) :=
      ha.differentiableAt.hasDerivAt.comp_of_eq (t : ℂ) hline rfl
    have hdiff : HasDerivAt (F j)
        (Complex.I ^ j * (deriv (iteratedDeriv j (amp χ)) (line x t) * Complex.I)) t :=
      hcomp.comp_ofReal.const_mul (Complex.I ^ j)
    apply hdiff.congr_deriv
    dsimp only [F]
    rw [iteratedDeriv_succ, pow_succ]
    ring
  · intro j hj t ht
    refine (hjet j hj t ht).trans ?_
    simpa only [div_one] using div_le_div_of_nonneg_left hlog.le zero_lt_one (hnorm t).le
  · intro j hj
    have hIm (t : ℝ) : |t| ≤ ‖line x t‖ := by
      simpa only [line, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
        Complex.ofReal_re, zero_add] using Complex.abs_im_le_norm (line x t)
    have hpos : T ≤ ‖line x T‖ := by simpa only [abs_of_pos ht0] using hIm T
    have hneg : T ≤ ‖line x (-T)‖ := by simpa only [abs_neg, abs_of_pos ht0] using hIm (-T)
    exact ⟨(hjet j hj T ⟨by linarith, le_rfl⟩).trans
        (div_le_div_of_nonneg_left hlog.le ht0 hpos),
      (hjet j hj (-T) ⟨le_rfl, by linarith⟩).trans
        (div_le_div_of_nonneg_left hlog.le ht0 hneg)⟩

end RHRedWeakPNT
