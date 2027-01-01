import CollatzDeltaOne.PrimeTransfer.Center

/-! Retain the central histogram's smaller loss at the original cutoff.
The median reserve is at least 3/8 - 109082/1000000 = 265918/1000000.
The strict unit period bound doubles that reserve in the final estimate. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.ReserveGain
open CollatzDeltaOne.Positive CollatzDeltaOne.Positive.Windows
open CollatzDeltaOne.Positive.Effective
open Filter Topology CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 9600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

private theorem budget :
    Rate.constant * Central.total + Rate.constant * geom 6 (99/100) ≤
      (109082 / 10000) * (((2^336:ℕ):ℝ))^4 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  norm_num [Central.total, Rate.constant, geom, ConditionalClosure.Reciprocal20.expConstant,
    Nat.factorial]

private theorem payment {K : ℝ} (hK : 0 ≤ K) {t : ℕ} (ht : 0 < t) :
    K / ((t:ℝ)+1)^2 ≤ K / (t:ℝ) - K / ((t+1:ℕ):ℝ) := by
  have hp : (0:ℝ) < t := by exact_mod_cast ht
  rw [Nat.cast_succ]
  calc
    _ ≤ K / ((t:ℝ) * (t+1)) := by
      apply div_le_div_of_nonneg_left hK (by positivity)
      nlinarith
    _ = _ := by field_simp <;> ring

private theorem retain {T : ℕ} {K : ℝ} (hp : 0 < T) (hK : 0 ≤ K)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2)
    (y t : ℕ) (ht : T ≤ t) :
    value T y - K / (T:ℝ) ≤ value t y := by
  have h : value T y - K / (T:ℝ) ≤ value t y - K / (t:ℝ) := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t h ih => linarith only [ih, hs t h y, payment hK (hp.trans_le h)]
  exact h.trans (sub_le_self _ (div_nonneg hK (Nat.cast_nonneg _)))

private theorem test {T : ℕ} {K : ℝ} (hp : 0 < T) (hK : 0 ≤ K)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2)
    {A : ℝ} (ha : Tendsto Inverse.mass atTop (𝓝 A)) (k : ℕ) :
    (value T (4*2^k) - K / (T:ℝ)) / (2:ℝ)^k ≤ 4*A := by
  apply Inverse.lower_of_frequent ha
  intro ε he
  refine frequently_atTop.2 ?_
  intro N
  let t := T + N
  refine ⟨k+t, (Nat.le_add_left N T).trans (Nat.le_add_left t k), ?_⟩
  refine (sub_le_self _ he.le).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < (2:ℝ)^k), mul_comm (Inverse.weight _)]
  exact (retain hp hK hs (4*2^k) t (Nat.le_add_right _ _)).trans
    ((value_upper _ _).trans (mass_le_weight _ k))

private theorem period_gain {k p : ℕ} (hk : k < p) :
    4 * (2127344 / 1000000 * (1 / (16 * (2:ℝ)^p))) ≤
      (265918 / 1000000) / (2:ℝ)^k := by
  have hh : (2:ℝ)^(k+1) ≤ 2^p := pow_le_pow_right₀ (by norm_num) hk
  rw [pow_succ] at hh
  rw [← mul_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

private theorem from_rate {T : ℕ} {K δ : ℝ} (ht : 2 ≤ T) (hK : 0 ≤ K)
    (hk : K / (T:ℝ) ≤ 109082 / 1000000)
    (hs : ∀ t ≥ T, ∀ y : ℕ, value t y ≤ value (t+1) y + K / ((t:ℝ)+1)^2)
    (hd : Tendsto share atTop (𝓝 δ)) :
    2127344 / 1000000 * floorAt (TowardOne.Median.rank T) ≤ δ := by
  obtain ⟨y,hy,hi⟩ := TowardOne.Median.kept_high T ht
  obtain ⟨k,hp,he⟩ := reach_bounded hy (TowardOne.Median.rank T)
  have hv : 3/8 ≤ value T (4*2^k) := by
    apply le_trans _ (TowardOne.Median.kept_lower T (4*2^k))
    rw [TowardOne.Median.kept_congr (t := T) he]
    exact hi
  obtain ⟨A,ha,_,_,hl⟩ := density_limit
  rw [tendsto_nhds_unique hd hl, floorAt, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ drift_pos.le
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 4)
  refine (period_gain hp).trans (le_trans ?_ (test (T := T) (by omega) hK hs ha k))
  exact div_le_div_of_nonneg_right (by linarith only [hv,hk]) (by positivity)

/-- Reuse the reserve estimate at any cutoff satisfying the same fourth-power budget. -/
theorem lower_of_fourth {D : ℕ} (hD : 500 ≤ D)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ t : ℕ, D ≤ t → (t:ℝ)^6 * err t ≤ A * (2:ℝ)^t)
    (hg : ∀ n : ℕ, ((n:ℝ)+1)^6 * (99/100:ℝ)^n ≤ B)
    (hc : Rate.constant*A + Rate.constant*B ≤ (109082 / 10000)*(D:ℝ)^4)
    {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) :
    2127344 / 1000000 * floorAt (TowardOne.Median.rank (100*D)) ≤ δ := by
  have ht : 50000 ≤ 100*D := Nat.mul_le_mul_left 100 hD
  have hs : 0 ≤ Rate.constant := by unfold Rate.constant; positivity
  refine from_rate (le_trans (by decide : 2 ≤ (50000:ℕ)) ht)
    (K := Rate.tailCostAt 3 D A B) (by unfold Rate.tailCostAt; positivity)
    ?_ (Rate.linear_rate_from 3 hD he hg) hd
  have hp : (0:ℝ) < D := Nat.cast_pos.mpr (by omega)
  rw [Rate.tailCostAt, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

/-- Every density limit is at least 2.127344 times the former central floor. -/
theorem lower {δ : ℝ} (hd : Tendsto share atTop (𝓝 δ)) :
    2127344 / 1000000 * Center.bound ≤ δ := by
  obtain ⟨hb,hg⟩ := geom_bound 6 (by norm_num : (0:ℝ) < 99/100) (by norm_num)
  exact lower_of_fourth (D := Center.cutoff) (by decide) (A := Central.total)
    (by unfold Central.total; positivity) hb Central.histogram hg budget hd

theorem gain : Center.bound < 2127344 / 1000000 * Center.bound := by
  simpa only [one_mul] using mul_lt_mul_of_pos_right
    (by norm_num : (1:ℝ) < 2127344 / 1000000) Center.density.1

theorem density :
    ∃ δ : ℝ, 2127344 / 1000000 * Center.bound ≤ δ ∧ δ ≤ 1 ∧
      Tendsto share atTop (𝓝 δ) := by
  obtain ⟨_,δ,_,hu,hd⟩ := Center.density
  exact ⟨δ, lower hd, hu, hd⟩

#print axioms lower
#print axioms gain
#print axioms density
end CollatzDeltaOne.PrimeTransfer.ReserveGain
end
