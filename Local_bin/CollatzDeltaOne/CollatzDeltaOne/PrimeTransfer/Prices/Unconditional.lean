import CollatzDeltaOne.PrimeTransfer.Prices.Lifts
import CollatzDeltaOne.PrimeTransfer.Prices.OrbitMass
import CollatzDeltaOne.Positive.Windows.Weighted.Density

/-!
Use short paths to 4 in the weighted average. There are no hypotheses
on the source weights, opening set, or terminal visits.
-/
noncomputable section
namespace CollatzDeltaOne.Positive.Windows.ShortPaths
open CollatzDeltaOne.Positive.Effective
open Finset Filter Topology CollatzUniformPrefixBound CollatzAP
open scoped Classical Real
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

def blocks : ℕ := 15 * Weighted.D + 1
def rank : ℕ := 3 * blocks + 4
def bound : ℝ := 2544000 / 1000000 * floorAt rank

private theorem cover (y : ℕ) (hy : y % 3 ≠ 0) :
    ∃ z, z ≡ y [MOD 3^Weighted.rank] ∧
      ∃ k : ℕ, k < 2*3^(rank-1) ∧ orbit k z = 4 := by
  obtain ⟨z,k,hk,hz,ho⟩ := Shortcut.short_reach (by decide : 0 < blocks) hy
  rw [← show rank-1 = 3*blocks+3 by decide] at hk
  exact ⟨z, hz.of_dvd (pow_dvd_pow _ (by decide : Weighted.rank ≤ 4*blocks+1)), k,hk,ho⟩

/-- Use any proved weighted estimate and any family of short paths
covering the corresponding precision. -/
theorem lower_from (e : Weighted.Estimate) (r : ℕ)
    (reach : ∀ y : ℕ, y % 3 ≠ 0 → ∃ z, z ≡ y [MOD 3^e.rank] ∧
      ∃ k : ℕ, k < 2*3^(r-1) ∧ orbit k z = 4)
    {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) :
    2544000 / 1000000 * floorAt r ≤ δ := by
  obtain ⟨A,ha,_,_,hl⟩ := density_limit
  rw [tendsto_nhds_unique hd hl, floorAt, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ drift_pos.le
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  apply Inverse.lower_of_frequent ha
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  let t := e.start + N
  obtain ⟨z,⟨k,hk,ho⟩,hv⟩ := e.high_on reach (show e.start ≤ t from Nat.le_add_right _ _)
  refine ⟨k+t, (Nat.le_add_left N e.start).trans (Nat.le_add_left t k), ?_⟩
  refine (sub_le_self _ he.le).trans ((Weighted.period_gain hk).trans ?_)
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^k), mul_comm (Inverse.weight _)]
  exact hv.trans ((Weighted.sample_upper e.stride _ _).trans (mass_le_orbit _ ho))

theorem lower {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) : bound ≤ δ :=
  lower_from Weighted.standard rank cover hd

theorem gain : Weighted.bound < bound :=
  mul_lt_mul_of_pos_left
    (CollatzDeltaOne.PrimeTransfer.Improved.floor_gain (r := rank) (s := Weighted.rank) (by decide))
    (by norm_num : (0:ℝ) < 2544000/1000000)

theorem density : ∃ δ : ℝ, bound ≤ δ ∧ δ ≤ 1 ∧ Tendsto share atTop (𝓝 δ) := by
  obtain ⟨δ,_,hu,hd⟩ := Weighted.density
  exact ⟨δ, lower hd, hu, hd⟩

theorem decimal {q N k : ℕ} (hq : q - 1 < 2251*k) (hN : 1074*k ≤ N) :
    1 / (10:ℝ)^((10:ℕ)^N) < floorAt q := by
  have hp : (3:ℕ)^(q-1) + 1 ≤ (10:ℕ)^N := by
    apply Nat.succ_le_of_lt
    refine lt_of_lt_of_le (pow_lt_pow_right₀ (by decide : 1 < (3:ℕ)) hq) ?_
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < (10:ℕ)) hN)
    rw [pow_mul (3:ℕ), pow_mul (10:ℕ)]
    exact Nat.pow_le_pow_left (by decide : (3:ℕ)^2251 ≤ 10^1074) _
  have hd : 16 * drift < 10 := by
    unfold drift
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4/3)]
  unfold floorAt
  rw [div_div]
  refine one_div_lt_one_div_of_lt (mul_pos (by positivity) drift_pos) ?_
  calc
    _ = ((2:ℝ)^2)^(3^(q-1)) * (16 * drift) := by
      rw [pow_mul (2:ℝ) 2, mul_comm 16, mul_assoc]
    _ < ((2:ℝ)^2)^(3^(q-1)) * 10 := mul_lt_mul_of_pos_left hd (by positivity)
    _ ≤ (10:ℝ)^(3^(q-1)) * 10 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
    _ = (10:ℝ)^(3^(q-1)+1) := (pow_succ _ _).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hp

/-- Unconditional lower bound for the natural density of positive
starts reaching 1 under the ordinary Collatz map. -/
theorem natural_density :
    ∃ δ : ℝ, 1 / (10:ℝ)^((10:ℕ)^6489047630161597957969656) < δ ∧ δ ≤ 1 ∧
      Tendsto (fun X : ℕ =>
        (DensityCounts.count (CollatzDensity.Predecessor 1) (X + 1) : ℝ) / (X : ℝ))
        atTop (𝓝 δ) := by
  obtain ⟨δ,hl,hu,hd⟩ := density
  have hf : floorAt rank ≤ bound :=
    le_mul_of_one_le_left (floorAt_pos rank).le (by norm_num : (1:ℝ) ≤ 2544000/1000000)
  refine ⟨δ, lt_of_lt_of_le ?_ (hf.trans hl), hu, hd⟩
  exact decimal (k := 6041943789722158247644) (by decide) (by decide)

#print axioms gain
#print axioms density
#print axioms natural_density
end CollatzDeltaOne.Positive.Windows.ShortPaths
end
