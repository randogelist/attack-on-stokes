import URHStrong.Spine.Analytics

/-!
Quantitative propagation between concentric disks. Compose with the
exponential covering of the annulus and use Hadamard's three lines.
The exponent only depends on the geometry of the two disks.
-/
set_option autoImplicit false
noncomputable section

namespace URHStrong
open Complex.HadamardThreeLines

private theorem propagate_hadamard (c w : ℂ) (R : ℝ)
    (hw : 1 < dist w c) (hR : dist w c < R)
    (A D : ℝ) (hA : 0 < A) (hD : 0 < D)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (Metric.closedBall c R))
    (houter : ∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ A)
    (hinner : ∀ z ∈ Metric.closedBall c 1, D * ‖f z‖ ≤ A) :
    ‖f w‖ ≤ A / D ^ (1 - Real.log (dist w c) / Real.log R) := by
  let g : ℂ → ℂ := fun z => c + Complex.exp z
  have hdg : Differentiable ℂ g := by unfold g; fun_prop
  have hRp : 0 < R := zero_lt_one.trans (hw.trans hR)
  have hl : 0 < Real.log R := Real.log_pos (hw.trans hR)
  have hdist (z : ℂ) : dist (g z) c = Real.exp z.re := by
    unfold g
    rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
  have hmaps (z : ℂ) (hz : z.re ≤ Real.log R) : g z ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, hdist]
    exact (Real.exp_le_exp.mpr hz).trans_eq (Real.exp_log hRp)
  have hdiff : DiffContOnCl ℂ (f ∘ g) (verticalStrip 0 (Real.log R)) := by
    apply (Metric.isClosed_closedBall.diffContOnCl_iff.mpr hf).comp hdg.diffContOnCl
    intro z hz
    exact hmaps z hz.2.le
  have hbd : BddAbove ((norm ∘ (f ∘ g)) '' verticalClosedStrip 0 (Real.log R)) := by
    refine ⟨A, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact houter (g z) (hmaps z hz.2)
  have hleft (z : ℂ) (hz : z ∈ Complex.re ⁻¹' ({0} : Set ℝ)) :
      ‖(f ∘ g) z‖ ≤ A / D := by
    change z.re = 0 at hz
    apply (le_div_iff₀ hD).mpr
    rw [mul_comm]
    apply hinner (g z)
    rw [Metric.mem_closedBall, hdist, hz, Real.exp_zero]
  have hright (z : ℂ) (hz : z ∈ Complex.re ⁻¹' ({Real.log R} : Set ℝ)) :
      ‖(f ∘ g) z‖ ≤ A := by
    change z.re = Real.log R at hz
    exact houter (g z) (hmaps z hz.le)
  have hw0 : 0 < dist w c := zero_lt_one.trans hw
  have hwc : w - c ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hw0)
  have hz : Complex.log (w-c) ∈ verticalClosedStrip 0 (Real.log R) := by
    change 0 ≤ (Complex.log (w-c)).re ∧ (Complex.log (w-c)).re ≤ Real.log R
    rw [Complex.log_re, ← dist_eq_norm]
    exact ⟨(Real.log_pos hw).le, (Real.log_lt_log hw0 hR).le⟩
  have h := norm_le_interp_of_mem_verticalClosedStrip' hl hz hdiff hbd hleft hright
  have he : (f ∘ g) (Complex.log (w-c)) = f w := by
    change f (c + Complex.exp (Complex.log (w-c))) = f w
    rw [Complex.exp_log hwc, add_comm c, sub_add_cancel]
  simp only [he, Complex.log_re, ← dist_eq_norm, sub_zero] at h
  refine h.trans_eq ?_
  rw [Real.div_rpow hA.le hD.le, div_mul_eq_mul_div₀, ← Real.rpow_add hA,
    sub_add_cancel, Real.rpow_one]

/-- A fixed positive exponent absorbs the allowed subpolynomial bias.
Taking kth powers uses only the two bounds n^k ≤ d and (1+b)^k ≤ d. -/
private theorem propagate_threshold (δ M X : ℝ) (hδ : 0 < δ)
    (hM : 0 < M) (hX : 0 < X) :
    ∃ k N : ℕ, 1 ≤ k ∧ ∀ d b : ℕ, N ≤ d → (1+b)^k ≤ d →
      0 < (d : ℝ) ∧ M * (1 + (b : ℝ)) / (d : ℝ)^δ < X := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / δ)
  obtain ⟨n, hn⟩ := exists_nat_gt (M / X)
  have hk0 : 0 < k := by
    exact_mod_cast (show 0 < (k : ℝ) from (by positivity : 0 < 2 / δ).trans hk)
  have hn0 : 0 < n := by exact_mod_cast (show 0 < (n : ℝ) from (div_pos hM hX).trans hn)
  have hδk : 2 ≤ δ * (k : ℝ) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hδ).mp hk).le
  have hnX : M < X * (n : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hX).mp hn
  refine ⟨k, n^k, hk0, ?_⟩
  intro d b hnd hbd
  have hd : 1 ≤ (d : ℝ) := by
    exact_mod_cast (show 1 ≤ d from (pow_pos hn0 k).trans_le hnd)
  have hd0 : 0 < (d : ℝ) := zero_lt_one.trans_le hd
  have hnd' : (n : ℝ)^k ≤ (d : ℝ) := by exact_mod_cast hnd
  have hbd' : (1 + (b : ℝ))^k ≤ (d : ℝ) := by exact_mod_cast hbd
  have hfactor : (n : ℝ) * (1 + (b : ℝ)) ≤ (d : ℝ)^δ := by
    apply le_of_pow_le_pow_left₀ hk0.ne' (Real.rpow_pos_of_pos hd0 δ).le
    calc
      _ = (n : ℝ)^k * (1 + (b : ℝ))^k := mul_pow _ _ _
      _ ≤ (d : ℝ) * d := mul_le_mul hnd' hbd' (by positivity) hd0.le
      _ = (d : ℝ)^(2 : ℝ) := by rw [Real.rpow_two, sq]
      _ ≤ (d : ℝ)^(δ * (k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hd hδk
      _ = _ := Real.rpow_mul_natCast hd0.le δ k
  refine ⟨hd0, (div_lt_iff₀ (Real.rpow_pos_of_pos hd0 δ)).mpr ?_⟩
  calc
    _ < X * (n : ℝ) * (1 + (b : ℝ)) := mul_lt_mul_of_pos_right hnX (by positivity)
    _ = X * ((n : ℝ) * (1 + (b : ℝ))) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hfactor hX.le

theorem propagate (c w : ℂ) (R : ℝ) (hw : 1 < dist w c) (hR : dist w c < R)
    (M : ℝ) (hM : 0 < M) (X : ℝ) (hX : 0 < X) :
    ∃ k N : ℕ, 1 ≤ k ∧ ∀ (d b : ℕ), N ≤ d → (1+b)^k ≤ d →
      ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.closedBall c R) →
        (∀ z ∈ Metric.closedBall c R, ‖f z‖ ≤ M * (1+(b:ℝ))) →
        (∀ z ∈ Metric.closedBall c 1, (d:ℝ) * ‖f z‖ ≤ M * (1+(b:ℝ))) →
        ‖f w‖ < X := by
  have hδ : 0 < 1 - Real.log (dist w c) / Real.log R := by
    apply sub_pos.mpr
    exact (div_lt_one (Real.log_pos (hw.trans hR))).mpr
      (Real.log_lt_log (zero_lt_one.trans hw) hR)
  obtain ⟨k, N, hk, hkn⟩ := propagate_threshold _ M X hδ hM hX
  refine ⟨k, N, hk, ?_⟩
  intro d b hd hb f hf houter hinner
  obtain ⟨hd0, hlt⟩ := hkn d b hd hb
  exact lt_of_le_of_lt (propagate_hadamard c w R hw hR (M * (1+(b:ℝ))) (d:ℝ)
    (by positivity) hd0 f hf houter hinner) hlt

end URHStrong
end
