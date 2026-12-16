import CX_01_OZDI.Spine.RR10_SineAdapters

noncomputable section
namespace CX01OZDI

def rrScaledSinc (w : ℂ) : ℂ :=
  Complex.sin ((Real.pi : ℂ) * w) / ((Real.pi : ℂ) * w)

theorem rr_root_sign (u v : ℂ) (h : u ^ 2 = v ^ 2) :
    u = v ∨ u = -v := by
  have hm : (u - v) * (u + v) = 0 := by
    calc
      (u - v) * (u + v) = u ^ 2 - v ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hm with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · right
    calc
      u = (u + v) - v := by ring
      _ = -v := by rw [h2]; ring

theorem rr_scaled_sinc_star (w : ℂ)
    (hsin : ∀ a : ℂ, star (Complex.sin a) = Complex.sin (star a)) :
    star (rrScaledSinc w) = rrScaledSinc (star w) := by
  unfold rrScaledSinc
  change (starRingEnd ℂ) (Complex.sin ((Real.pi : ℂ) * w) /
    ((Real.pi : ℂ) * w)) = _
  rw [map_div₀]
  change star (Complex.sin ((Real.pi : ℂ) * w)) /
    star ((Real.pi : ℂ) * w) = _
  rw [hsin]
  have hmul : star ((Real.pi : ℂ) * w) = (Real.pi : ℂ) * star w := by
    change (starRingEnd ℂ) ((Real.pi : ℂ) * w) = _
    rw [map_mul]
    congr 1
    change star (Real.pi : ℂ) = (Real.pi : ℂ)
    simp
  rw [hmul]

theorem rr_sine_reflection
    (hsq : ∀ z : ℂ, Complex.sqrt z ^ 2 = z)
    (hsin : ∀ a : ℂ, star (Complex.sin a) = Complex.sin (star a)) :
    ∀ z : ℂ, reflect rrSine z = rrSine z := by
  intro z
  by_cases hz : z = 0
  · subst z
    simp [reflect, rrSine]
  have hzstar : star z ≠ 0 := by
    intro h
    apply hz
    simpa using congrArg (fun w : ℂ => star w) h
  have hroot : (star (Complex.sqrt (star z))) ^ 2 = (Complex.sqrt z) ^ 2 := by
    rw [hsq z, ← star_pow, hsq (star z), star_star]
  unfold reflect rrSine
  rw [if_neg hzstar, if_neg hz]
  change star (rrScaledSinc (Complex.sqrt (star z))) = rrScaledSinc (Complex.sqrt z)
  rw [rr_scaled_sinc_star _ hsin]
  rcases rr_root_sign _ _ hroot with h | h
  · rw [h]
  · rw [h]
    exact rr_sinc_scaled_neg _

end CX01OZDI
