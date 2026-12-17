import CX_01_OZDI.Spine.RR11_SineReflection

noncomputable section
namespace CX01OZDI

-- Candidate API searches, to be elaborated only on an authorized worker.
theorem rr_native_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  first
  | exact Complex.sq_sqrt z
  | exact Complex.sqrt_sq z
  | simpa [pow_two] using Complex.sqrt_mul_self z
  | simp [Complex.sqrt, ← Complex.cpow_nat_mul]
  | exact?

theorem rr_native_sin_star (z : ℂ) :
    star (Complex.sin z) = Complex.sin (star z) := by
  change (starRingEnd ℂ) (Complex.sin z) = Complex.sin ((starRingEnd ℂ) z)
  first
  | exact Complex.conj_sin z
  | exact (Complex.sin_conj z).symm
  | simp [Complex.sin, map_div₀, map_sub, map_mul, Complex.exp_conj]
  | exact?

theorem rr_native_sin_zero (w : ℂ)
    (h : Complex.sin ((Real.pi : ℂ) * w) = 0) :
    ∃ n : ℤ, w = (n : ℂ) := by
  have hz : ∃ n : ℤ, (Real.pi : ℂ) * w = (n : ℂ) * (Real.pi : ℂ) := by
    first
    | exact?
    | rw [Complex.sin_eq_zero_iff] at h
      obtain ⟨n, hn⟩ := h
      exact ⟨n, by first | exact hn | exact hn.symm | linear_combination hn | linear_combination -hn⟩
  obtain ⟨n, hn⟩ := hz
  refine ⟨n, ?_⟩
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  apply mul_left_cancel₀ hp
  simpa [mul_comm] using hn

end CX01OZDI
