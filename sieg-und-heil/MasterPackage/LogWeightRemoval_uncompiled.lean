import MasterPackage.AffineDyadicAbundance_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.LogWeightRemoval

open AffineDyadicAbundance_uncompiled

attribute [local instance] Classical.propDecidable

/-!
SOURCE ONLY — UNCOMPILED.
Generic fixed-order logarithmic deweighting. The support may impose
arbitrary additional arithmetic constraints. For every fixed 0<a<1,
remove the first floor(X^a) starts; their normalized count is o(1).
On the remaining support the weight lies between
(a log X)^k and ((2-a) log X)^k. No quantitative error rate in the
weighted limit and no prime-distribution theorem is assumed here.
-/

def supportCount (P : ℕ → Prop) (R X : ℕ) : ℕ :=
  ((Finset.Icc R X).filter P).card

def supportMass (P : ℕ → Prop) (w : ℕ → ℝ) (R X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc R X, if P n then w n else 0

def normalizedCount (P : ℕ → Prop) (k X : ℕ) : ℝ :=
  (supportCount P 1 X : ℝ) * (Real.log (X : ℝ))^k / (X : ℝ)

def normalizedMass (P : ℕ → Prop) (w : ℕ → ℝ) (X : ℕ) : ℝ :=
  supportMass P w 1 X / (X : ℝ)

def earlyBudget (a : ℝ) (k X : ℕ) : ℝ :=
  (X : ℝ)^a * (Real.log (X : ℝ))^k / (X : ℝ)

theorem supportCount_cast_eq_sum (P : ℕ → Prop) (R X : ℕ) :
    (supportCount P R X : ℝ) =
      ∑ n ∈ Finset.Icc R X, if P n then (1 : ℝ) else 0 := by
  classical
  unfold supportCount
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem supportCount_prefix_le (P : ℕ → Prop) (X : ℕ) :
    supportCount P 1 X ≤ X := by
  classical
  unfold supportCount
  calc
    _ ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
    _ = X := by simp [Nat.card_Icc]

theorem supportCount_split (P : ℕ → Prop) (A X : ℕ) (hAX : A ≤ X) :
    (supportCount P 1 X : ℝ) =
      (supportCount P 1 A : ℝ) + (supportCount P (A+1) X : ℝ) := by
  simp only [supportCount_cast_eq_sum]
  exact sum_Icc_one_split (fun n => if P n then (1 : ℝ) else 0) A X hAX

theorem supportMass_split (P : ℕ → Prop) (w : ℕ → ℝ)
    (A X : ℕ) (hAX : A ≤ X) :
    supportMass P w 1 X = supportMass P w 1 A + supportMass P w (A+1) X := by
  unfold supportMass
  exact sum_Icc_one_split (fun n => if P n then w n else 0) A X hAX

theorem supportMass_nonneg (P : ℕ → Prop) (w : ℕ → ℝ)
    (hw : ∀ n : ℕ, P n → 0 ≤ w n) (R X : ℕ) :
    0 ≤ supportMass P w R X := by
  unfold supportMass
  apply Finset.sum_nonneg
  intro n hn
  by_cases hp : P n
  · simpa [hp] using hw n hp
  · simp [hp]

theorem supportMass_le_count_mul (P : ℕ → Prop) (w : ℕ → ℝ)
    (R X : ℕ) (B : ℝ)
    (h : ∀ n ∈ Finset.Icc R X, P n → w n ≤ B) :
    supportMass P w R X ≤ (supportCount P R X : ℝ) * B := by
  classical
  unfold supportMass supportCount
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _n ∈ (Finset.Icc R X).filter P, B := by
      apply Finset.sum_le_sum
      intro n hn
      have hh := Finset.mem_filter.mp hn
      exact h n hh.1 hh.2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem count_mul_le_supportMass (P : ℕ → Prop) (w : ℕ → ℝ)
    (R X : ℕ) (B : ℝ)
    (h : ∀ n ∈ Finset.Icc R X, P n → B ≤ w n) :
    (supportCount P R X : ℝ) * B ≤ supportMass P w R X := by
  classical
  unfold supportMass supportCount
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _n ∈ (Finset.Icc R X).filter P, B := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro n hn
      have hh := Finset.mem_filter.mp hn
      exact h n hh.1 hh.2

/-- The subpower-sized initial segment is negligible at the count scale. -/
theorem earlyBudget_tendsto_zero (a : ℝ) (ha : a < 1) (k : ℕ) :
    Tendsto (earlyBudget a k) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have he : 0 < ε/2 := by linarith
  have hsmall : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x ^ (k : ℝ)‖ ≤ (ε/2) * ‖x ^ (1-a)‖ :=
    (Real.isLittleO_log_rpow_rpow_atTop (s := 1-a) (k : ℝ)
      (by linarith)).bound he
  have hNat : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hNat.eventually hsmall)
  refine ⟨max N 2,?_⟩
  intro X hX
  have hX2 : 2 ≤ X := (le_max_right _ _).trans hX
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  have hrpow : 0 ≤ (X : ℝ)^(1-a) := Real.rpow_nonneg hx.le _
  have hA : 0 ≤ (X : ℝ)^a := Real.rpow_nonneg hx.le _
  have hh := hN X ((le_max_left _ _).trans hX)
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hlog _), abs_of_nonneg hrpow] at hh
  have hp : (X : ℝ)^a * (X : ℝ)^(1-a) = (X : ℝ) := by
    rw [← Real.rpow_add hx, show a+(1-a) = (1 : ℝ) by ring, Real.rpow_one]
  have hmul := mul_le_mul_of_nonneg_left hh hA
  have hbound : earlyBudget a k X ≤ ε/2 := by
    unfold earlyBudget
    apply (div_le_iff₀ hx).mpr
    calc
      _ ≤ (X : ℝ)^a * ((ε/2) * (X : ℝ)^(1-a)) := hmul
      _ = (ε/2) * ((X : ℝ)^a * (X : ℝ)^(1-a)) := by ring
      _ = _ := by rw [hp]
  have hnon : 0 ≤ earlyBudget a k X := by
    unfold earlyBudget
    exact div_nonneg (mul_nonneg hA (pow_nonneg hlog _)) hx.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon]
  linarith

/-- The literal finite comparison underlying the deweighting theorem. -/
theorem finite_deweight_sandwich
    (P : ℕ → Prop) (w : ℕ → ℝ) (hw : ∀ n, P n → 0 ≤ w n)
    (k X : ℕ) (hX : 2 ≤ X) (a : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hUpper : ∀ n : ℕ, 1 ≤ n → n ≤ X → P n →
      w n ≤ ((2-a)*Real.log (X : ℝ))^k)
    (hLower : ∀ n : ℕ, n ≤ X → (X : ℝ)^a < (n : ℝ) → P n →
      (a*Real.log (X : ℝ))^k ≤ w n) :
    normalizedMass P w X / (2-a)^k ≤ normalizedCount P k X ∧
      normalizedCount P k X ≤ normalizedMass P w X / a^k + earlyBudget a k X := by
  let A : ℕ := ⌊(X : ℝ)^a⌋₊
  let L : ℝ := Real.log (X : ℝ)
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hL : 0 ≤ L := Real.log_nonneg hx1
  have haPow : 0 < a^k := pow_pos ha _
  have hbPow : 0 < (2-a)^k := pow_pos (by linarith) _
  have hAX : A ≤ X := by
    dsimp [A]
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le hx1 ha1.le).trans_eq
      (Real.rpow_one _)
  have hEarly : (supportCount P 1 A : ℝ) ≤ (X : ℝ)^a := by
    have hc : (supportCount P 1 A : ℝ) ≤ (A : ℝ) := by
      exact_mod_cast supportCount_prefix_le P A
    exact hc.trans (show (A : ℝ) ≤ (X : ℝ)^a from
      Nat.floor_le (Real.rpow_nonneg hx.le _))
  have hUp := supportMass_le_count_mul P w 1 X (((2-a)*L)^k)
    (fun n hn hp => hUpper n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2 hp)
  have hLow := count_mul_le_supportMass P w (A+1) X ((a*L)^k)
    (fun n hn hp => by
      have hAn : A < n := by have := (Finset.mem_Icc.mp hn).1; omega
      have hn0 : n ≠ 0 := by omega
      have hnr : (X : ℝ)^a < (n : ℝ) := (Nat.floor_lt' hn0).mp hAn
      exact hLower n (Finset.mem_Icc.mp hn).2 hnr hp)
  have hSplit := supportCount_split P A X hAX
  have hMass := supportMass_split P w A X hAX
  have hNon := supportMass_nonneg P w hw 1 A
  have hUp' : supportMass P w 1 X ≤
      ((2-a)^k) * ((supportCount P 1 X : ℝ) * L^k) := by
    rw [mul_pow] at hUp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hUp
  have hLow' : a^k * ((supportCount P (A+1) X : ℝ) * L^k) ≤
      supportMass P w 1 X := by
    rw [mul_pow] at hLow
    have hm : supportMass P w (A+1) X ≤ supportMass P w 1 X := by
      linarith
    have hTail : a^k * ((supportCount P (A+1) X : ℝ) * L^k) ≤
        supportMass P w (A+1) X := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hLow
    exact hTail.trans hm
  constructor
  · unfold normalizedMass normalizedCount
    have hh := div_le_div_of_nonneg_right hUp' hx.le
    apply (div_le_iff₀ hbPow).mpr
    calc
      _ ≤ ((2-a)^k) * ((supportCount P 1 X : ℝ) * L^k) / (X : ℝ) := hh
      _ = ((supportCount P 1 X : ℝ) * L^k / (X : ℝ)) * (2-a)^k := by ring
  · have hTail : (supportCount P (A+1) X : ℝ)*L^k ≤
        supportMass P w 1 X / a^k :=
      (le_div_iff₀ haPow).mpr (by simpa only [mul_comm] using hLow')
    have hHead := mul_le_mul_of_nonneg_right hEarly (pow_nonneg hL k)
    have hAll : (supportCount P 1 X : ℝ)*L^k ≤
        supportMass P w 1 X / a^k + (X : ℝ)^a*L^k := by
      rw [hSplit, add_mul]
      linarith
    unfold normalizedCount normalizedMass earlyBudget
    calc
      _ ≤ (supportMass P w 1 X / a^k + (X : ℝ)^a*L^k) / (X : ℝ) :=
        div_le_div_of_nonneg_right hAll hx.le
      _ = _ := by rw [add_div]; ring

/-- An open condition at 1 has a witness strictly between 0 and 1. -/
theorem exists_unit_left_of_eventually (p : ℝ → Prop)
    (h : ∀ᶠ t in 𝓝 (1 : ℝ), p t) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ p a := by
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp h
  let d : ℝ := min (ε/2) (1/2)
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hd1 : d ≤ 1/2 := min_le_right _ _
  have hde : d ≤ ε/2 := min_le_left _ _
  refine ⟨1-d,by linarith,by linarith, hball ?_⟩
  rw [Real.dist_eq, show 1-d-1 = -d by ring, abs_neg, abs_of_nonneg hd.le]
  linarith

/-- Full deweighting under pointwise support bounds at each fixed power
threshold. The bounds need only hold eventually in X. -/
theorem LOG_WEIGHT_REMOVAL
    (P : ℕ → Prop) (w : ℕ → ℝ) (k : ℕ)
    (hw : ∀ n, P n → 0 ≤ w n) {σ : ℝ}
    (hMass : Tendsto (normalizedMass P w) atTop (𝓝 σ))
    (hWeights : ∀ a : ℝ, 0 < a → a < 1 →
      ∀ᶠ X : ℕ in atTop,
        (∀ n : ℕ, 1 ≤ n → n ≤ X → P n →
          w n ≤ ((2-a)*Real.log (X : ℝ))^k) ∧
        (∀ n : ℕ, n ≤ X → (X : ℝ)^a < (n : ℝ) → P n →
          (a*Real.log (X : ℝ))^k ≤ w n)) :
    Tendsto (normalizedCount P k) atTop (𝓝 σ) := by
  have hsand (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
      ∀ᶠ X : ℕ in atTop,
        normalizedMass P w X / (2-a)^k ≤ normalizedCount P k X ∧
        normalizedCount P k X ≤ normalizedMass P w X / a^k +
          earlyBudget a k X := by
    filter_upwards [hWeights a ha ha1, eventually_ge_atTop (2 : ℕ)] with X hh hX
    exact finite_deweight_sandwich P w hw k X hX a ha ha1 hh.1 hh.2
  apply tendsto_order.2
  constructor
  · intro l hl
    have hc : ContinuousAt (fun t : ℝ => σ / (2-t)^k) 1 := by
      apply continuousAt_const.div
      · exact ((continuous_const.sub continuous_id).pow k).continuousAt
      · norm_num
    have hE : ∀ᶠ t in 𝓝 (1 : ℝ), l < σ / (2-t)^k :=
      hc.tendsto.eventually (gt_mem_nhds (by simpa using hl))
    obtain ⟨a,ha,ha1,hlA⟩ := exists_unit_left_of_eventually _ hE
    have hb : (2-a)^k ≠ 0 := ne_of_gt (pow_pos (by linarith) _)
    have hlim : Tendsto (fun X : ℕ => normalizedMass P w X / (2-a)^k)
        atTop (𝓝 (σ/(2-a)^k)) :=
      hMass.div tendsto_const_nhds hb
    filter_upwards [hlim.eventually (gt_mem_nhds hlA), hsand a ha ha1] with X hX hB
    exact hX.trans_le hB.1
  · intro u hu
    have hc : ContinuousAt (fun t : ℝ => σ / t^k) 1 := by
      apply continuousAt_const.div
      · exact (continuous_id.pow k).continuousAt
      · norm_num
    have hE : ∀ᶠ t in 𝓝 (1 : ℝ), σ/t^k < u :=
      hc.tendsto.eventually (lt_mem_nhds (by simpa using hu))
    obtain ⟨a,ha,ha1,huA⟩ := exists_unit_left_of_eventually _ hE
    have hlim : Tendsto (fun X : ℕ =>
        normalizedMass P w X / a^k + earlyBudget a k X)
        atTop (𝓝 (σ/a^k)) := by
      have h := (hMass.div tendsto_const_nhds (ne_of_gt (pow_pos ha k))).add
        (earlyBudget_tendsto_zero a ha1 k)
      simpa only [add_zero] using h
    filter_upwards [hlim.eventually (lt_mem_nhds huA), hsand a ha ha1] with X hX hB
    exact hB.2.trans_lt hX

#print axioms earlyBudget_tendsto_zero
#print axioms finite_deweight_sandwich
#print axioms LOG_WEIGHT_REMOVAL

end MasterPackage.LogWeightRemoval
