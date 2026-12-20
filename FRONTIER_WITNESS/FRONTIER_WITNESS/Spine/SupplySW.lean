import FRONTIER_WITNESS.Spine.Supply

/-! Conversion from the standard uniform theta form of Siegel--Walfisz.
A fixed relative error at the bottom of the character tower is insufficient
for these shrinking cells. The input specifies an arbitrary log power. -/

noncomputable section
open Finset Filter
open scoped BigOperators Classical

namespace FrontierWitness

/-- Same inclusive convention as RHRedWeakPNT.thetaAP. -/
def ordinaryTheta (q a : ℕ) (u : ℝ) : ℝ :=
  ∑ p ∈ (Iic ⌊u⌋₊).filter Nat.Prime, if p % q = a then Real.log p else 0

/-- The classical theorem, with natural powers, for all reduced classes.
This is a proof argument and is not supplied by the weak-PNT window. -/
def UniformThetaSaving : Prop :=
  ∀ A D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ q : ℕ,
    1 < q → (q : ℝ) ≤ (Real.log u)^A → ∀ a : ℕ, a.Coprime q → a < q →
      |ordinaryTheta q a u - u / (q.totient : ℝ)| ≤ C * u / (Real.log u)^D

namespace Cell

theorem theta_eq_ordinary {q : ℕ} (hq : 1 < q) (u : ℝ) :
    theta q u = ordinaryTheta q 1 u := by
  have heq : primesTo q u =
      ((Iic ⌊u⌋₊).filter Nat.Prime).filter (fun p => p % q = 1) := by
    ext p
    have hmod : p ≡ 1 [MOD q] ↔ p % q = 1 := by
      simp only [Nat.ModEq, Nat.mod_eq_of_lt hq]
    simp only [primesTo, mem_filter, mem_Icc, mem_Iic]
    constructor
    · rintro ⟨⟨_, hpu⟩, hp, hm⟩
      exact ⟨⟨hpu, hp⟩, hmod.mp hm⟩
    · rintro ⟨⟨hpu, hp⟩, hm⟩
      have hd : q ∣ p - 1 := (hmod.mpr hm).symm.dvd'
      have hp2 := hp.two_le
      have hqp := Nat.le_of_dvd (show 0 < p - 1 by omega) hd
      exact ⟨⟨by omega, hpu⟩, hp, hmod.mpr hm⟩
  unfold theta ordinaryTheta
  rw [heq, Finset.sum_filter]

private theorem rpow_to_nat {X u : ℝ} (hx : 1 < X) (hL : 1 ≤ Real.log X)
    (hxu : X ≤ u) (E : ℝ) :
    (Real.log X)^E ≤ (Real.log u)^⌈E⌉₊ := by
  calc
    _ ≤ (Real.log X)^(⌈E⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil E)
    _ = (Real.log X)^⌈E⌉₊ := Real.rpow_natCast _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.log_pos hx).le
      (Real.log_le_log (zero_lt_one.trans hx) hxu) _

/-- Absorb the totient, both endpoints, and the unspecified constant
by applying the textbook bound with D = a + ceil B + 1. -/
private theorem absorb {X B u C : ℝ} {a q : ℕ}
    (hx : 1 < X) (hL : 1 ≤ Real.log X)
    (hscale : 8 * C / Real.log 2 ≤ Real.log X) (hc : 0 < C)
    (hl : X ≤ u) (hu : u ≤ 2 * X)
    (hq : 1 < q) (hqlog : (q : ℝ) ≤ (Real.log u)^a)
    (he : |ordinaryTheta q 1 u - u / (q.totient : ℝ)| ≤
      C * u / (Real.log u)^(a + ⌈B⌉₊ + 1)) :
    |(q.totient : ℝ) * theta q u - u| ≤ width X B / 4 := by
  have hx0 := zero_lt_one.trans hx
  have hu0 := hx0.trans_le hl
  have hlog := Real.log_pos (hx.trans_le hl)
  have hlog2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hlogB := Real.rpow_pos_of_pos (Real.log_pos hx) B
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (zero_lt_one.trans hq))
  have hφ' : (q.totient : ℝ) ≤ (Real.log u)^a :=
    (Nat.cast_le.mpr (Nat.totient_le q)).trans hqlog
  have hnum : 8 * C ≤ Real.log u * Real.log 2 :=
    (div_le_iff₀ hlog2).mp (hscale.trans (Real.log_le_log hx0 hl))
  have hprod := mul_le_mul_of_nonneg_left
    (mul_le_mul (rpow_to_nat hx hL hl B) hnum (by positivity)
      (pow_nonneg hlog.le _)) hx0.le
  have hwidth : width X B / 4 = X * Real.log 2 / (4 * (Real.log X)^B) := by
    unfold width
    field_simp <;> ring
  have hid : (q.totient : ℝ) * theta q u - u =
      (q.totient : ℝ) * (ordinaryTheta q 1 u - u / (q.totient : ℝ)) := by
    rw [theta_eq_ordinary hq, mul_sub, mul_div_cancel₀ _ hφ.ne']
  rw [hid, abs_mul, abs_of_pos hφ]
  calc
    _ ≤ (Real.log u)^a * (C * u / (Real.log u)^(a + ⌈B⌉₊ + 1)) :=
      mul_le_mul hφ' he (abs_nonneg _) (pow_nonneg hlog.le _)
    _ ≤ (Real.log u)^a * (C * (2 * X) / (Real.log u)^(a + ⌈B⌉₊ + 1)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu hc.le) (by positivity)) (by positivity)
    _ = C * (2 * X) / ((Real.log u)^⌈B⌉₊ * Real.log u) := by
      rw [pow_succ, pow_add, mul_assoc ((Real.log u)^a), ← mul_div_assoc]
      exact mul_div_mul_left _ _ (pow_pos hlog a).ne'
    _ ≤ _ := by
      rw [hwidth, div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = X * ((Real.log X)^B * (8 * C)) := by ring
        _ ≤ X * ((Real.log u)^⌈B⌉₊ * (Real.log u * Real.log 2)) := hprod
        _ = _ := by ring

end Cell

/-- Pass from an arbitrary-power saving for all classes to the two
uniform endpoint estimates used in the arithmetic supply. -/
theorem uniformTheta_to_cells (h : UniformThetaSaving) : CellSiegelWalfisz := by
  intro M hm h4 A B _ _
  obtain ⟨C, hc, htheta⟩ := h ⌈A⌉₊ (⌈A⌉₊ + ⌈B⌉₊ + 1)
  obtain ⟨U, hU⟩ := eventually_atTop.mp htheta
  filter_upwards [eventually_ge_atTop U, eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (8 * C / Real.log 2))]
    with X hX hx hl hcX
  intro k hk hkA u hu hu'
  have hM : 1 < M := lt_of_lt_of_le (by decide : 1 < 4) (Nat.le_of_dvd hm h4)
  have hq : 1 < M^k := one_lt_pow₀ hM (by omega)
  have hlog := hkA.trans (Cell.rpow_to_nat hx hl hu A)
  exact Cell.absorb hx hl hcX hc hu hu' hq hlog
    (hU u (hX.trans hu) _ hq hlog 1 (by simp) hq)

theorem cellSupply_of_theta (h : UniformThetaSaving) (pairs : CellPairSieve) :
    CellSupply :=
  cellSupply_of_sieve (uniformTheta_to_cells h) pairs

end FrontierWitness
end
