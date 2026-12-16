import CX_01_OZDI.Spine.RR04_ImaginaryRecovery

noncomputable section
namespace CX01OZDI

-- Pure complex algebra; no analytical admission assumption.
theorem rr_equal_norm_im_zero (a b : ℂ) (ha : a ≠ 0)
    (h : ‖a * (1 + Complex.I * b)‖ = ‖a * (1 - Complex.I * b)‖) :
    b.im = 0 := by
  rw [norm_mul, norm_mul] at h
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have he : ‖1 + Complex.I * b‖ = ‖1 - Complex.I * b‖ := by
    apply mul_left_cancel₀ hn
    exact h
  have hs := congrArg (fun x : ℝ => x ^ 2) he
  rw [Complex.sq_norm, Complex.sq_norm] at hs
  simp [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im] at hs
  nlinarith

-- Pointwise reflection assumptions are explicit until native adapters are checked.
theorem rr_minimal_dual_imaginary (S : ℂ → ℂ)
    (hS : ∀ z, reflect S z = S z)
    (hNZ : ∀ z : ℂ, 0 < z.im → S z ≠ 0)
    (hF : ∀ p : Poly, ∀ z : ℂ, reflect (PFunctional p) z = PFunctional p z) :
    RRMinimalDualHB S → RRMinimalImaginary := by
  intro h p hp z hz
  obtain ⟨hplus, hminus⟩ := h p hp
  have hs : star (S (star z)) = S z := hS z
  have hf : star (PFunctional p (star z)) = PFunctional p z := hF p z
  have hpz := hplus z hz
  have hmz := hminus z hz
  have hI : star (Complex.I : ℂ) = -Complex.I := by simp [Complex.star_def]
  have ep : reflect (fun w => S w * (1 + Complex.I * PFunctional p w)) z =
      S z * (1 - Complex.I * PFunctional p z) := by
    simp only [reflect, star_mul, star_add, star_one, hs, hf, hI]
    ring
  have em : reflect (fun w => S w * (1 - Complex.I * PFunctional p w)) z =
      S z * (1 + Complex.I * PFunctional p z) := by
    simp only [reflect, star_mul, star_sub, star_one, hs, hf, hI]
    ring
  rw [ep] at hpz
  rw [em] at hmz
  exact rr_equal_norm_im_zero (S z) (PFunctional p z) (hNZ z hz)
    (le_antisymm hmz hpz)
end CX01OZDI
