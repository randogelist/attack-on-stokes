import AttackOnTPC.RHTPC.Spine.DeficitTest

/-!
# From a coefficient comparison to the integer deficit test

The comparison uses fixed constants for all large cutoffs. The floor in
the order costs a bounded factor. Strict exponent gaps absorb this factor
and the additional linear factor in the order.
-/
set_option autoImplicit false
noncomputable section

open Filter

namespace AttackOnTPC.RHTPC

/-- Only the eventual coefficient inequality is an input. -/
def DeficitRatio : Prop :=
  ¬ _root_.RiemannHypothesis →
    ∃ (t : ℕ) (c A B C D : ℝ), 0 < t ∧ 0 < c ∧ 0 < A ∧ 0 < B ∧ B < 1 ∧
      0 < C ∧ 0 < D ∧ 5 / 2 < c * Real.log A ∧ c * Real.log C < t ∧
      ∀ᶠ X : ℕ in atTop,
        let k := ⌊c * Real.log (X : ℝ)⌋₊
        1 ≤ D * ((k : ℝ) + 1) * (B^k + (X : ℝ)^(-(t : ℝ)) * C^k +
          (A^k)⁻¹ * deficit X)

private theorem deficit_factor_small (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, 2 * (1 + 2 * H ((X+2)^2)^3) < (X : ℝ)^δ := by
  have hs := (isLittleO_log_rpow_rpow_atTop 3 hd).bound
    (by norm_num : 0 < (1 : ℝ) / 2000)
  have hg := (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 8)
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    (hs.and (hg.and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1))))
  obtain ⟨N, hN⟩ := exists_nat_gt Y
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 : ℕ)] with X hx h2
  obtain ⟨hb, hp, hl⟩ := hY (X : ℝ) (hN.le.trans (Nat.cast_le.mpr hx))
  change 8 ≤ (X : ℝ)^δ at hp
  change 1 ≤ Real.log (X : ℝ) at hl
  have hl0 : 0 ≤ Real.log (X : ℝ) := zero_le_one.trans hl
  change ‖Real.log (X : ℝ) ^ (3 : ℝ)‖ ≤ 1 / 2000 * ‖(X : ℝ)^δ‖ at hb
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (pow_nonneg hl0 3),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) δ)] at hb
  have hm : H ((X+2)^2) ≤ 5 * Real.log (X : ℝ) := by
    rw [H_eq]
    refine (harmonic_le_one_add_log _).trans ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_two]
    have hlog := Real.log_le_log (show (0 : ℝ) < ((X+2 : ℕ) : ℝ) by positivity)
      (show ((X+2 : ℕ) : ℝ) ≤ (X : ℝ)^2 by
        exact_mod_cast (show X+2 ≤ X^2 by nlinarith))
    rw [Real.log_pow, Nat.cast_two] at hlog
    linarith only [hlog, hl]
  have hc := pow_le_pow_left₀ (divisor_H_nonneg _) hm 3
  linarith only [hb, hp, hc]

theorem deficitTest_of_power
    (h : ¬ _root_.RiemannHypothesis → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ X : ℕ in atTop, (X : ℝ) ^ ((5 : ℝ) / 2 + δ) ≤ deficit X) : DeficitTest := by
  intro hf
  obtain ⟨δ, hd, hg⟩ := h hf
  filter_upwards [hg, deficit_factor_small (2 * δ) (by positivity),
    eventually_ge_atTop (1 : ℕ)] with X hx hb hX
  have hp : 0 < (X : ℝ) := Nat.cast_pos.mpr hX
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hx 2)
  rw [← Real.rpow_mul_natCast hp.le,
    show (5 / 2 + δ) * ((2 : ℕ) : ℝ) = 5 + 2 * δ by push_cast; ring,
    Real.rpow_add hp, Real.rpow_ofNat]
  unfold deficitCap
  rw [show 2 * (X : ℝ)^5 * (1 + 2 * H ((X+2)^2)^3) =
       (X : ℝ)^5 * (2 * (1 + 2 * H ((X+2)^2)^3)) by ring]
  exact mul_lt_mul_of_pos_left hb (pow_pos hp 5)

/-- The floor changes the exponential weight by at most exp |log E|. -/
private theorem deficit_floor_cost {x E c u : ℝ} (hx : 0 < x) (hE : 0 < E)
    (hc : 0 ≤ c * Real.log x) :
    x^u * E^⌊c * Real.log x⌋₊ ≤ Real.exp |Real.log E| * x^(u + c * Real.log E) := by
  let k := ⌊c * Real.log x⌋₊
  have hl : (k : ℝ) ≤ c * Real.log x := Nat.floor_le hc
  have hu : c * Real.log x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have herr : |(k : ℝ) - c * Real.log x| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hu], by linarith only [hl]⟩
  have hb : Real.log E * ((k : ℝ) - c * Real.log x) ≤ |Real.log E| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) herr
  change x^u * E^k ≤ _
  rw [← Real.rpow_natCast E k, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hE,
    Real.rpow_def_of_pos hx, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith only [hb]

private theorem deficit_order_small {c D E u : ℝ} (hc : 0 < c) (hD : 0 < D)
    (hE : 0 < E) (hgap : u + c * Real.log E < 0) :
    ∀ᶠ X : ℕ in atTop,
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      D * ((k : ℝ) + 1) * ((X : ℝ)^u * E^k) ≤ 1 / 4 := by
  let q := u + c * Real.log E
  let K := D * (c + 1) * Real.exp |Real.log E|
  have hK : 0 < K := by unfold K; positivity
  have hq : 0 < -q := neg_pos.mpr hgap
  have hs := (isLittleO_log_rpow_atTop hq).bound
    (by positivity : 0 < (1 / 4 : ℝ) / K)
  obtain ⟨Y, hY⟩ := eventually_atTop.1
    (hs.and (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)))
  obtain ⟨N, hN⟩ := exists_nat_gt Y
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ)] with X hn hx
  obtain ⟨hb, hl⟩ := hY (X : ℝ) (hN.le.trans (Nat.cast_le.mpr hn))
  have hp : 0 < (X : ℝ) := Nat.cast_pos.mpr hx
  change 1 ≤ Real.log (X : ℝ) at hl
  have hl0 := zero_le_one.trans hl
  have hcl := mul_nonneg hc.le hl0
  let k := ⌊c * Real.log (X : ℝ)⌋₊
  have hk : (k : ℝ) + 1 ≤ (c + 1) * Real.log (X : ℝ) := by
    have hu : (k : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le hcl
    linarith only [hu, hl]
  change ‖Real.log (X : ℝ)‖ ≤ (1 / 4) / K * ‖(X : ℝ)^(-q)‖ at hb
  rw [Real.norm_of_nonneg hl0, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),
    div_mul_eq_mul_div, le_div_iff₀ hK] at hb
  change D * ((k : ℝ) + 1) * ((X : ℝ)^u * E^k) ≤ 1 / 4
  calc
    _ ≤ (D * ((c + 1) * Real.log (X : ℝ))) *
        (Real.exp |Real.log E| * (X : ℝ)^q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hk hD.le)
        (deficit_floor_cost (u := u) hp hE hcl)
        (mul_nonneg (Real.rpow_nonneg hp.le _) (pow_nonneg hE.le _))
        (mul_nonneg hD.le (mul_nonneg (by positivity) hl0))
    _ = Real.log (X : ℝ) * K / (X : ℝ)^(-q) := by
      rw [Real.rpow_neg hp.le, div_inv_eq_mul]
      unfold K
      ring
    _ ≤ _ := (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr hb

theorem power_of_deficitRatio (h : DeficitRatio) :
    ¬ _root_.RiemannHypothesis → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ X : ℕ in atTop, (X : ℝ)^((5 : ℝ) / 2 + δ) ≤ deficit X := by
  intro hf
  obtain ⟨t,c,A,B,C,D,_ht,hc,hA,hB,hB1,hC,hD,ha,hct,hcmp⟩ := h hf
  let δ : ℝ := (c * Real.log A - 5 / 2) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr ha)
  have gb : (0 : ℝ) + c * Real.log B < 0 := by
    rw [zero_add]
    exact mul_neg_of_pos_of_neg hc (Real.log_neg hB hB1)
  have gc : -(t : ℝ) + c * Real.log C < 0 := by linarith only [hct]
  have ga : (5 : ℝ) / 2 + δ + c * Real.log (A⁻¹) < 0 := by
    rw [Real.log_inv]
    unfold δ
    linarith only [ha]
  refine ⟨δ, hd, ?_⟩
  filter_upwards [hcmp, deficit_order_small hc hD hB gb, deficit_order_small hc hD hC gc,
    deficit_order_small hc hD (inv_pos.mpr hA) ga] with X hm hb htail hlast
  let k := ⌊c * Real.log (X : ℝ)⌋₊
  let F := D * ((k : ℝ) + 1)
  change 1 ≤ F * (B^k + (X : ℝ)^(-(t : ℝ)) * C^k + (A^k)⁻¹ * deficit X) at hm
  change F * ((X : ℝ)^(0 : ℝ) * B^k) ≤ 1 / 4 at hb
  rw [Real.rpow_zero, one_mul] at hb
  change F * ((X : ℝ)^(-(t : ℝ)) * C^k) ≤ 1 / 4 at htail
  change F * ((X : ℝ)^((5 : ℝ)/2 + δ) * (A⁻¹)^k) ≤ 1 / 4 at hlast
  rw [inv_pow, mul_comm ((X : ℝ)^((5 : ℝ)/2 + δ))] at hlast
  by_contra! hbad
  have hF : 0 ≤ F := by unfold F; positivity
  have hsmall : F * ((A^k)⁻¹ * deficit X) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbad.le
      (inv_nonneg.mpr (pow_nonneg hA.le k))) hF).trans hlast
  linarith only [hm, hb, htail, hsmall]

theorem deficitTest_of_ratio (h : DeficitRatio) : DeficitTest :=
  deficitTest_of_power (power_of_deficitRatio h)

end AttackOnTPC.RHTPC
