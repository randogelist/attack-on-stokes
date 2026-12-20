import AttackOnTPC.RHTPC.Spine.MellinCoefficients

/-!
# Rates for the two Mellin expansions

Choose the center (t+2)² and scale by b = (t+2)² + 2. A geometric
bound on the entire real expansion and a strictly faster growing
shifted expansion suffice. There is no prescribed truncation in n
or order depending on X in the hypothesis.
-/
set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

def mellinScale (t : ℕ) : ℝ := ((t:ℝ) + 2)^2 + 2

def MellinRates : Prop :=
  ¬ _root_.RiemannHypothesis →
    ∃ (t : ℕ) (τ L G D : ℝ), 0 < t ∧ 1 ≤ L ∧ L < G ∧ 0 < D ∧
      5 / 2 < (t:ℝ)^2 * Real.log L ∧
      (∀ m : ℕ, ‖packetCoeff (mellinScale t) 0 m‖ ≤ D * L^m) ∧
      ∀ᶠ k : ℕ in atTop, ∃ m : ℕ, m ≤ k ∧ G^k ≤ ‖packetCoeff (mellinScale t) τ m‖

private theorem scale_gap {x A : ℝ} (hx : 0 < x) (hA : 0 < A)
    (hg : 5/2 < x^2 * Real.log A) :
    let u := (x+1)*(x+2)
    x^2 * Real.log (((u + x + 4) / u) / A) < x := by
  let u := (x+1)*(x+2)
  have hu : 0 < u := by unfold u; positivity
  have hp : 0 < (u + x + 4) / u := by positivity
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) (sq_nonneg x)
  have hr : x^2 * ((u + x + 4) / u - 1) ≤ x + 1 := by
    field_simp
    unfold u
    nlinarith
  change x^2 * Real.log (((u + x + 4) / u) / A) < x
  rw [Real.log_div hp.ne' hA.ne']
  linarith only [hg,h,hr]

private theorem ratio_eventually {a b : ℝ} (ha : 0 < a) (hab : a < b) (D : ℝ) :
    ∀ᶠ k : ℕ in atTop, D * a^k < b^k := by
  have h : 1 < b / a := (one_lt_div ha).2 hab
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt h).eventually (eventually_gt_atTop D)] with k hk
  change D < (b/a)^k at hk
  rw [div_pow] at hk
  exact (lt_div_iff₀ (pow_pos ha k)).mp hk

theorem coefficients_of_rates (h : MellinRates) : MellinCoefficients := by
  intro hf
  obtain ⟨t,τ,L,G,D,ht,hL,hLG,hD,hg,hr,hs⟩ := h hf
  obtain ⟨A,hLA,hAG⟩ := exists_between hLG
  have hl := zero_lt_one.trans_le hL
  have ha := hl.trans hLA
  have hx : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hga := hg.trans_le (mul_le_mul_of_nonneg_left
    (Real.log_le_log hl hLA.le) (sq_nonneg (t:ℝ)))
  let u := ((t:ℝ)+1)*((t:ℝ)+2)
  have hu : 0 < u := by unfold u; positivity
  have he : u + t + 4 = mellinScale t := by unfold u mellinScale; ring
  refine ⟨t,u,(t:ℝ)^2,A,τ,ht,hu,by positivity,ha,hga,scale_gap hx ha hga,?_⟩
  filter_upwards [hs,ratio_eventually hl hLA D,ratio_eventually ha hAG 2] with k hk h1 h2
  obtain ⟨m,hm,hshift⟩ := hk
  rw [he]
  refine ⟨m,hm,?_,h2.trans_le hshift⟩
  exact (hr m).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hm) hD.le).trans h1.le)

theorem deficitTest_of_rates (h : MellinRates) : DeficitTest :=
  deficitTest_of_coefficients (coefficients_of_rates h)

end AttackOnTPC.RHTPC
