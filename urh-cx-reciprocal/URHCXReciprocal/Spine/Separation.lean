import Mathlib

/-! Algebraic separation of poles for the moving inverse Cayley map. -/

set_option autoImplicit false
noncomputable section

namespace URHCXSpine.Reciprocal

def poleQ (σ t τ : ℝ) : ℝ :=
  ((σ + 16) ^ 2 + (t - τ) ^ 2) / (2 * σ - 1)

def poleLeading (σ : ℝ) : ℝ := 1 / (2 * σ - 1)

def poleLinear (σ t : ℝ) : ℝ := (-2 * t) / (2 * σ - 1)

theorem poleQ_expand (σ t τ : ℝ) :
    poleQ σ t τ = poleLeading σ * τ ^ 2 + poleLinear σ t * τ + poleQ σ t 0 := by
  unfold poleQ poleLeading poleLinear
  ring

theorem pole_eq_of_coefficients {σ t σ' t' : ℝ}
    (hs : 1 / 2 < σ) (hs' : 1 / 2 < σ')
    (h₂ : poleLeading σ = poleLeading σ')
    (h₁ : poleLinear σ t = poleLinear σ' t') :
    σ = σ' ∧ t = t' := by
  have hd : 2 * σ - 1 ≠ 0 := by linarith
  have hd' : 2 * σ' - 1 ≠ 0 := by linarith
  unfold poleLeading at h₂
  have he := (div_eq_div_iff hd hd').mp h₂
  have hσ : σ = σ' := by linarith
  subst σ'
  unfold poleLinear at h₁
  have ht : -2 * t = -2 * t' := mul_right_cancel₀ hd ((div_eq_div_iff hd hd).mp h₁)
  exact ⟨rfl, by linarith⟩

private theorem poleQ_slope (σ t : ℝ) {x y : ℝ} (h : x ≠ y) :
    (poleQ σ t x - poleQ σ t y) / (x - y) =
      poleLeading σ * (x + y) + poleLinear σ t := by
  rw [poleQ_expand σ t x, poleQ_expand σ t y]
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  ring

/-- Distinct poles in the right half-plane can tie at most twice. -/
theorem pole_eq_of_three_shifts {σ t σ' t' x y z : ℝ}
    (hs : 1 / 2 < σ) (hs' : 1 / 2 < σ')
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ex : poleQ σ t x = poleQ σ' t' x)
    (ey : poleQ σ t y = poleQ σ' t' y)
    (ez : poleQ σ t z = poleQ σ' t' z) :
    σ = σ' ∧ t = t' := by
  have a : poleLeading σ * (x + y) + poleLinear σ t =
      poleLeading σ' * (x + y) + poleLinear σ' t' := by
    rw [← poleQ_slope σ t hxy, ← poleQ_slope σ' t' hxy, ex, ey]
  have b : poleLeading σ * (x + z) + poleLinear σ t =
      poleLeading σ' * (x + z) + poleLinear σ' t' := by
    rw [← poleQ_slope σ t hxz, ← poleQ_slope σ' t' hxz, ex, ez]
  have hmul : (poleLeading σ - poleLeading σ') * (y - z) = 0 := by
    linear_combination a - b
  have h₂ := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hyz))
  rw [h₂] at a
  exact pole_eq_of_coefficients hs hs' h₂ (add_left_cancel a)

/-- Squared radius of the inverse image of σ + it at center 17 + iτ. -/
def inverseRadiusSq (σ t τ : ℝ) : ℝ :=
  ((σ - 17) ^ 2 + (t - τ) ^ 2) / ((σ + 16) ^ 2 + (t - τ) ^ 2)

theorem inverseRadiusSq_complement {σ : ℝ} (hs : 1 / 2 < σ) (t τ : ℝ) :
    1 - inverseRadiusSq σ t τ = 33 / poleQ σ t τ := by
  have hbase : 0 < σ + 16 := by linarith
  have hd : 0 < (σ + 16) ^ 2 + (t - τ) ^ 2 := by positivity
  unfold inverseRadiusSq poleQ
  rw [div_div_eq_mul_div]
  apply (eq_div_iff hd.ne').mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
  ring

end URHCXSpine.Reciprocal
end
