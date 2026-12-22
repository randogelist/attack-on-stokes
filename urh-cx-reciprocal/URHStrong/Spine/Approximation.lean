import URHStrong.Spine.AnalyticRow
import URHStrong.Spine.Pick
import URHStrong.Spine.HarmonicExtension

/-!
Normalize the Pick interpolant and the harmonic bias by the same quadratic.
The difference from the paired logarithmic derivative vanishes at every
sampled node. The bounds on each fixed inner half-plane are uniform in the
block length, with at most linear dependence on the bias.
-/
set_option autoImplicit false
noncomputable section

namespace URHStrong.Exclusion

private theorem shift_one {z : ℂ} (hz : z ∈ rightDomain) : 1 ≤ ‖z+5‖ := by
  refine le_trans ?_ (Complex.re_le_norm (z+5))
  rw [Complex.add_re, Complex.re_ofNat]
  change (1:ℝ)/2 < z.re at hz
  linarith only [hz]

private theorem shift_sq {z : ℂ} (hz : z ∈ rightDomain) : 1 ≤ ‖z+5‖^2 :=
  one_le_pow₀ (shift_one hz)

private theorem shift_ne {z : ℂ} (hz : z ∈ rightDomain) : (z+5)^2 ≠ 0 :=
  pow_ne_zero 2 (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (shift_one hz)))

private theorem shift_bound {z : ℂ} (hz : z ∈ rightDomain) : ‖z‖ ≤ 6 * ‖z+5‖^2 := by
  have ht := norm_sub_le (z+5) (5:ℂ)
  rw [add_sub_cancel_right, Complex.norm_ofNat] at ht
  linarith only [ht, shift_sq hz, sq_nonneg (‖z+5‖ - 1)]

private theorem anchor {r : Row} (hr : Regular r) {C : ℝ} (hC : 0 < C)
    (hq : ∀ z ∈ far, ‖q r z‖ ≤ C) (b : ℕ) :
    exactSample r b 0 ≤ (|(URHConditional.harmonic 6 : ℝ)|+C)*(1+(b:ℝ)) := by
  have ht := (Complex.re_le_norm _).trans (hq _ (node_far 0))
  rw [q_node hr, Complex.ofReal_re] at ht
  have hb : 0 ≤ (b:ℝ) := Nat.cast_nonneg b
  simp only [exactSample, Nat.add_zero]
  linarith only [ht, abs_nonneg (URHConditional.harmonic 6 : ℝ),
    mul_le_mul_of_nonneg_left (le_abs_self (URHConditional.harmonic 6 : ℝ)) hb,
    mul_nonneg hC.le hb]

private theorem interp_bound {δ B t : ℝ} (hδ : 0 < δ) (hB : 0 < B)
    {b : ℕ} (ht : t ≤ B*(1+(b:ℝ))) {z w : ℂ} (hz : δ ≤ 2*z.re-1)
    (hw : ‖w‖ ≤ 4*t*‖z+5‖^2/(11*(2*z.re-1))) :
    ‖w‖ ≤ (4*B/(11*δ))*(1+(b:ℝ))*‖z+5‖^2 := by
  calc
    ‖w‖ ≤ 4*t*‖z+5‖^2/(11*(2*z.re-1)) := hw
    _ ≤ 4*(B*(1+(b:ℝ)))*‖z+5‖^2/(11*δ) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num)) (sq_nonneg _))
        (by positivity) (by linarith only [hz])
    _ = _ := by ring

private theorem bias_bound {A : ℝ} (hA : 0 < A) {z w : ℂ} (hz : z ∈ rightDomain)
    (hw : ‖w‖ ≤ A*‖z‖) (b : ℕ) :
    ‖(b:ℂ)*w‖ ≤ 6*A*(1+(b:ℝ))*‖z+5‖^2 := by
  rw [norm_mul, Complex.norm_natCast]
  calc
    _ ≤ (1+(b:ℝ))*(A*(6*‖z+5‖^2)) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one)
        (hw.trans (mul_le_mul_of_nonneg_left (shift_bound hz) hA.le))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem approximation {r : Row} (hr : Regular r) (δ : ℝ) (hδ : 0 < δ) (hδ7 : δ ≤ 7) :
    ∃ M : ℝ, 0 < M ∧ ∀ d b : ℕ, 1 ≤ d →
      (∀ v : Fin d → ℝ, 0 ≤ URHConditional.quad
        (URHConditional.kernel (exactSample r b)) d v) →
      ∃ U D : ℂ → ℂ, DifferentiableOn ℂ U rightDomain ∧
        (∀ z ∈ rightDomain, δ ≤ 2*z.re-1 → ‖U z‖ ≤ M*(1+(b:ℝ))) ∧
        DifferentiableOn ℂ D far ∧ (∀ z ∈ far, ‖D z‖ ≤ M*(1+(b:ℝ))) ∧
        (∀ i : ℕ, i < d → D (node i) = 0) ∧
        ∀ z ∈ far, D z = q r z/(z+5)^2 + U z := by
  obtain ⟨C, hC, hq⟩ := q_bound hr
  obtain ⟨H, A, hA, hdH, hH, hnH⟩ := harmonic_extension
  let B : ℝ := |(URHConditional.harmonic 6 : ℝ)| + C
  have hB : 0 < B := by unfold B; positivity
  let T := 6*A + 4*B/(11*δ)
  have hT : 0 < T := by unfold T; positivity
  refine ⟨C+T, by positivity, ?_⟩
  intro d b hd hp
  obtain ⟨f, hdf, _, hnf, hf⟩ := pick_growth (exactSample r b) d hd hp
  have h₀ : exactSample r b 0 ≤ B*(1+(b:ℝ)) := anchor hr hC hq b
  let U : ℂ → ℂ := fun z => ((b:ℂ)*H z - f z)/(z+5)^2
  let D : ℂ → ℂ := fun z => q r z/(z+5)^2 + U z
  have he : DifferentiableOn ℂ (fun z : ℂ => (z+5)^2) rightDomain := by fun_prop
  have hc : DifferentiableOn ℂ (fun _ : ℂ => (b:ℂ)) rightDomain := differentiableOn_const _
  have hdU : DifferentiableOn ℂ U rightDomain :=
    ((hc.mul hdH).sub hdf).div he (fun _ hz => shift_ne hz)
  have hdD : DifferentiableOn ℂ D far :=
    ((q_diff hr).div (he.mono far_right) (fun _ hz => shift_ne (far_right hz))).add
      (hdU.mono far_right)
  have hU (z : ℂ) (hz : z ∈ rightDomain) (hs : δ ≤ 2*z.re-1) :
      ‖U z‖ ≤ T*(1+(b:ℝ)) := by
    unfold U
    rw [norm_div, norm_pow]
    apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one (shift_sq hz))).mpr
    refine (norm_sub_le _ _).trans ?_
    have ha := bias_bound hA hz (hH z hz) b
    have hb := interp_bound hδ hB h₀ hs (hf z hz)
    unfold T
    rw [add_mul, add_mul]
    exact add_le_add ha hb
  refine ⟨U, D, hdU, ?_, hdD, ?_, ?_, fun _ _ => rfl⟩
  · intro z hz hs
    exact (hU z hz hs).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity))
  · intro z hz
    have hs : δ ≤ 2*z.re-1 := by
      change 4 < z.re at hz
      linarith only [hz, hδ7]
    have hqz : ‖q r z/(z+5)^2‖ ≤ C*(1+(b:ℝ)) := by
      rw [norm_div, norm_pow]
      have h₂ := shift_sq (far_right hz)
      apply (div_le_iff₀ (lt_of_lt_of_le zero_lt_one h₂)).mpr
      calc
        ‖q r z‖ ≤ C := hq z hz
        _ ≤ C*(1+(b:ℝ)) :=
          le_mul_of_one_le_right hC.le (le_add_of_nonneg_right (Nat.cast_nonneg b))
        _ ≤ _ := le_mul_of_one_le_right (by positivity) h₂
    unfold D
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add hqz (hU z (far_right hz) hs))
  · intro i hi
    unfold D U
    rw [q_node hr, hnH i, hnf i hi, ← add_div]
    unfold exactSample
    push_cast
    ring

end URHStrong.Exclusion
end
