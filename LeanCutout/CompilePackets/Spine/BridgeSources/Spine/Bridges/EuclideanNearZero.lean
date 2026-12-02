import Spine.Bridges.StokesHeat
import Spine.Bridges.AnnularPacket
namespace AttackOnStokes.Bridges.EuclideanNearZero
open MeasureTheory Set Filter FourierTrace
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section
variable {d : ℕ}

private theorem lower_symbol {ell u : ℝ} (hell : 0 ≤ ell) (hu : 0 ≤ u) :
    ‖Real.exp (-u*ell) * (Real.sqrt (1+ell))⁻¹ - 1‖ ≤ (1+u)*ell := by
  let k := Real.exp (-u*ell); let j := (Real.sqrt (1+ell))⁻¹
  have pm : 0 < 1+ell := by linarith
  have hs : 1 ≤ Real.sqrt (1+ell) := Real.one_le_sqrt.mpr (by linarith)
  have hpos : 0 < Real.sqrt (1+ell) := zero_lt_one.trans_le hs
  have hj : 0 ≤ j := inv_nonneg.mpr hpos.le
  have hj1 : j ≤ 1 := inv_le_one_of_one_le₀ hs
  have hkj : 0 ≤ k := (Real.exp_pos _).le
  have hk : k ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hell)
  have h1 : 1 - k ≤ u*ell := by dsimp [k]; linarith [Real.add_one_le_exp (-u*ell)]
  have hsle : Real.sqrt (1+ell) ≤ 1+ell := by nlinarith [Real.sq_sqrt pm.le,mul_nonneg (sub_nonneg.mpr hs) hpos.le]
  have hinv := (one_div_le_one_div_of_le hpos hsle)
  have h2 : 1-j ≤ ell := by
    have e : 1-ell ≤ 1/(1+ell) := (le_div_iff₀ pm).mpr (by nlinarith [sq_nonneg ell])
    dsimp [j]; simp only [one_div] at e hinv; linarith
  change ‖k*j-1‖ ≤ _
  rw [Real.norm_of_nonpos (sub_nonpos.mpr (mul_le_one₀ hk hj hj1))]
  nlinarith only [h1,h2,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hj1)]

private theorem norm_sq (x : StokesHeat.H (euclidean d)) : ‖x‖^2 = ∫ ξ, ‖x.1 ξ‖^2 := by
  change ‖x.1‖^2 = _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun _ => real_inner_self_eq_norm_sq _)

/-- The heat evolute of each normalized near-zero packet is uniformly
close in the lower coordinate space, including its initial embedding. -/
theorem heat_close {ε u : ℝ} (hε : 0 < ε) (hu : 0 ≤ u) (a : StokesHeat.H (euclidean d))
    (ha : ‖a‖=1) (hs : ∀ᵐ ξ, ¬(ε/2 < ‖ξ‖ ∧ ‖ξ‖ < ε) → a.1 ξ = 0) :
    ‖StokesHeat.heat (euclidean d) true u (StokesSpectrum.J (euclidean d) a) - a‖ ≤ (1+u)*(4*Real.pi^2*ε^2) := by
  let M := euclidean d
  let b := StokesHeat.heat M true u (StokesSpectrum.J M a)
  let C := (1+u)*(4*Real.pi^2*ε^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply (sq_le_sq₀ (norm_nonneg _) hC).mp
  change ‖b-a‖^2 ≤ C^2
  rw [← mul_one (C^2),← one_pow 2,← ha,norm_sq,norm_sq,← integral_const_mul]
  apply integral_mono_ae ((Lp.memLp (b-a).1).integrable_norm_pow (p:=2) (by decide)) (((Lp.memLp a.1).integrable_norm_pow (p:=2) (by decide)).const_mul (C^2))
  filter_upwards [StokesHeat.physical M (b:=true) hu (StokesSpectrum.J M a),multiplier_ae M (lower M) a,Lp.coeFn_sub b.1 a.1,hs] with ξ he hj hb hout
  change ‖(b.1-a.1) ξ‖^2 ≤ _
  rw [hb]; change ‖b.1 ξ-a.1 ξ‖^2 ≤ _
  rw [show b.1 ξ = _ from he,hj,smul_smul]
  have sub (x : Velocity d) (c : ℝ) : c • x - x = (c-1) • x := by rw [sub_smul,one_smul]
  rw [sub,norm_smul,mul_pow]
  by_cases h : ε/2 < ‖ξ‖ ∧ ‖ξ‖ < ε
  · have ell : StokesSpectrum.wave M true ξ = 4*Real.pi^2*‖ξ‖^2 := by change 1 + _ - 1 = _; ring
    have hpos : 0 ≤ 4*Real.pi^2*‖ξ‖^2 := by positivity
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖Real.exp (-u * StokesSpectrum.wave M true ξ) * (Real.sqrt (1+4*Real.pi^2*‖ξ‖^2))⁻¹ - 1‖ ≤ _
    rw [ell]; apply (lower_symbol hpos hu).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.2.le 2) (by positivity)
  · change _ * ‖a.1 ξ‖^2 ≤ C^2*‖a.1 ξ‖^2
    rw [hout h]; simp


theorem embed_contraction (a : StokesHeat.H (euclidean d)) : ‖StokesSpectrum.J (euclidean d) a‖ ≤ ‖a‖ := by
  let M := euclidean d
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq,norm_sq]
  apply integral_mono_ae ((Lp.memLp (StokesSpectrum.J M a).1).integrable_norm_pow (p:=2) (by decide)) ((Lp.memLp a.1).integrable_norm_pow (p:=2) (by decide))
  filter_upwards [multiplier_ae M (lower M) a] with ξ he
  rw [he,norm_smul]
  apply pow_le_pow_left₀ (by positivity)
  apply mul_le_of_le_one_left (norm_nonneg _)
  change ‖(Real.sqrt (M.m ξ))⁻¹‖ ≤ 1
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (M.one_le ξ))

#print axioms heat_close
end
end AttackOnStokes.Bridges.EuclideanNearZero
