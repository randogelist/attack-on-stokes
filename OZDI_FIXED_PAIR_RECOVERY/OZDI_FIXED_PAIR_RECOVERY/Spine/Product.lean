import OZDI_FIXED_PAIR_RECOVERY.Spine.TransportCore
import OZDI_FIXED_PAIR_RECOVERY.Spine.Reflection
import OZDI_FIXED_PAIR_RECOVERY.Spine.Jets
import OZDI_FIXED_PAIR_RECOVERY.Spine.Regular

/-! Derivation of the conjugate germ. Work with the unregularized reflected
zeta function until after transport, so that every factor is analytic at zero. -/

noncomputable section
namespace OZDI.FixedPair
open Polynomial Filter
open scoped Topology
local notation "πc" => (Real.pi : ℂ)

theorem product_germ (k : ℕ) (hk : 0 < k) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ᶠ z : ℂ in 𝓝 (0:ℂ),
      (πc * (z / 2)) * (riemannZeta (-(2*(k:ℂ))+z) * riemannZeta (-(2*(k:ℂ)) + -z)) *
        Complex.cos (z / 2 * πc) =
      Q.eval z * (z * -z) * (riemannZeta (2*(k:ℂ)+1-z) *
        riemannZeta (2*(k:ℂ)+1- -z)) * Complex.sin (z / 2 * πc) := by
  obtain ⟨P,hP,h⟩ := reflection_shape_at_zero k hk
  let Q : Polynomial ℂ := C ((πc / 2)^2) * P * P.comp (-X)
  have hp : πc ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hn : Q.eval 0 ≠ 0 := by
    simp only [Q, eval_mul, eval_C, eval_comp, eval_neg, eval_X, neg_zero]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero hp two_ne_zero)) hP) hP
  refine ⟨Q, fun he => hn (by rw [he, eval_zero]), ?_⟩
  have ht : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using (show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).neg
  filter_upwards [h, ht.eventually h, gamma_pair] with z hz hz' hΓ
  rw [hz, hz']
  simp only [Q, eval_mul, eval_C, eval_comp, eval_neg, eval_X, neg_div, neg_mul,
    Complex.sin_neg, sub_neg_eq_add, Complex.cpow_neg]
  let t := z / 2 * πc
  have hbase : 2 * πc ≠ 0 := mul_ne_zero two_ne_zero hp
  have hx : (2 * πc)^z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hbase)
  change Complex.Gamma (1-z)*Complex.Gamma (1+z)*(Complex.sin t)^2*Complex.cos t =
    t*Complex.sin t at hΓ
  calc
    _ = (πc * (z / 2)) * -(P.eval z * P.eval (-z)) * ((2 * πc)^z * ((2 * πc)^z)⁻¹) *
        (riemannZeta (2*(k:ℂ)+1-z) * riemannZeta (2*(k:ℂ)+1+z)) *
        (Complex.Gamma (1-z)*Complex.Gamma (1+z)*(Complex.sin t)^2*Complex.cos t) := by
          dsimp only [t]
          ring
    _ = _ := by
      rw [mul_inv_cancel₀ hx, hΓ]
      dsimp only [t]
      ring

theorem reflection_germ (k : ℕ) (hk : 0 < k) : ReflectionGerm k := by
  intro σ U V hu hv
  obtain ⟨Q,hQ,h⟩ := product_germ k hk
  have ha := transport_plus k hk σ U hu
  have hb := transport_minus k hk σ V hv
  have hi := Transports.id σ
  have hl := ((transports_half_mul σ πc).mul (hb.mul hb.comp_neg)).mul
    (transports_cos σ πc)
  have hr := (((transport_poly σ Q).mul (hi.mul hi.comp_neg)).mul
    (ha.mul ha.comp_neg)).mul (transports_sin σ πc)
  have he := hl.transfer hr h
  refine ⟨Q.map σ.toRingHom, map_poly_ne_zero σ Q hQ, ?_⟩
  have hnz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, hnz] with z hz hn
  have hn' : z ≠ 0 := hn
  have rel (w : ℂ) (hw : w ≠ 0) :
      riemannZeta (-(2*(k:ℂ))+w) + w * V.eval w = w * minusBranch k V w := by
    rw [minusBranch, mul_add, mul_div_cancel₀ _ hw]
  simp only [Pi.mul_apply, rel z hn', rel (-z) (neg_ne_zero.mpr hn')] at hz
  apply mul_left_cancel₀ (mul_ne_zero hn' (neg_ne_zero.mpr hn'))
  unfold lhs rhs plusBranch
  linear_combination hz

end OZDI.FixedPair
