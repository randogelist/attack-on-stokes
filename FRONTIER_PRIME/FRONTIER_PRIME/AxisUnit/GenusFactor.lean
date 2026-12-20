import FRONTIER_PRIME.AxisUnit.Defs

/-! A genus-one factor and the sign of a reflected logarithmic derivative. -/

namespace FrontierPrime.AU
set_option autoImplicit false

noncomputable def genusFactor (ρ z : ℂ) : ℂ :=
  (1 - z / ρ) * Complex.exp (z / ρ)

theorem genus_diff (ρ : ℂ) : Differentiable ℂ (genusFactor ρ) := by
  intro z
  have hd := (hasDerivAt_id' z).div_const ρ
  exact (hd.const_sub (1 : ℂ)).differentiableAt.mul hd.cexp.differentiableAt

theorem genus_deriv {ρ z : ℂ} (hρ : ρ ≠ 0) (hz : z ≠ ρ) :
    genusFactor ρ z ≠ 0 ∧ logDeriv (genusFactor ρ) z = (z - ρ)⁻¹ + ρ⁻¹ := by
  have hd := (hasDerivAt_id' z).div_const ρ
  have hs := hd.const_sub (1 : ℂ)
  have hn : 1 - z / ρ ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    exact hz (((div_eq_iff hρ).mp he.symm).trans (one_mul ρ))
  have he := Complex.exp_ne_zero (z / ρ)
  have hlin : logDeriv (fun w : ℂ => 1 - w / ρ) z = (z - ρ)⁻¹ := by
    rw [logDeriv_apply, hs.deriv, div_eq_iff hn]
    have hne : z - ρ ≠ 0 := sub_ne_zero.mpr hz
    field_simp <;> ring
  have hexp : logDeriv (fun w : ℂ => Complex.exp (w / ρ)) z = ρ⁻¹ := by
    rw [logDeriv_apply, hd.cexp.deriv, div_eq_iff he, one_div, mul_comm]
  refine ⟨mul_ne_zero hn he, ?_⟩
  exact (logDeriv_mul (f := fun w : ℂ => 1 - w / ρ)
    (g := fun w : ℂ => Complex.exp (w / ρ)) z hn he
    hs.differentiableAt hd.cexp.differentiableAt).trans (congrArg₂ (· + ·) hlin hexp)

theorem reflected_deriv {Q : ℂ → ℂ} (hd : Differentiable ℂ Q)
    (h : ∀ z, Q (1 - z) = Q z) (z : ℂ) :
    logDeriv Q (1 - z) = -logDeriv Q z := by
  have hv := (hasDerivAt_id' z).const_sub (1 : ℂ)
  have he : Q ∘ (fun w : ℂ => 1 - w) = Q := funext h
  have hc := logDeriv_comp (f := Q) (g := fun w : ℂ => 1 - w) (x := z)
    (hd (1 - z)) hv.differentiableAt
  rw [he, hv.deriv, mul_neg_one] at hc
  rw [hc, neg_neg]

end FrontierPrime.AU
