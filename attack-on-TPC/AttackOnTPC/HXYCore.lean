import AttackOnTPC.AxiomaticTraceCore

set_option autoImplicit false
noncomputable section

open Filter
open scoped Topology BigOperators
open AttackOnTPC.TraceReceiver

namespace AttackOnTPC.HXY

/-! Literal ordered two-cutoff H_XY receiver. The only imported TPC
proof dependency is the previously compiled arithmetic trace core.
No identification with the original RH H_XY is asserted. -/

def prefixError (A : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 X, |A n - QuarterGap.ratio n|

def HXY (A : ℕ → ℝ) (X Y : ℕ) : ℝ :=
  (finiteTrace A Y - (X : ℝ)) / (1 + finiteTrace A Y) -
    ((X : ℝ) + 1) * prefixError A X

/-- Literal iterated real limit: for each fixed X the inner Y limit
exists, and the resulting sequence converges to 1 as X tends to infinity. -/
def HXYClosure (A : ℕ → ℝ) : Prop :=
  ∃ L : ℕ → ℝ,
    (∀ X : ℕ, Tendsto (HXY A X) atTop (𝓝 (L X))) ∧
    Tendsto L atTop (𝓝 1)

theorem trace_nonneg (A : ℕ → ℝ) (Y : ℕ) :
    0 ≤ finiteTrace A Y := by
  unfold finiteTrace
  apply Finset.sum_nonneg
  intro n _
  unfold pairWeight
  have hg (j : ℕ) : 0 ≤ primeGate A j := by
    unfold primeGate
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  exact mul_nonneg (hg n) (hg (n + 2))

theorem prefixError_nonneg (A : ℕ → ℝ) (X : ℕ) :
    0 ≤ prefixError A X := by
  unfold prefixError
  exact Finset.sum_nonneg (fun n _ => abs_nonneg (A n - QuarterGap.ratio n))

theorem error_le_prefix (A : ℕ → ℝ) {n X : ℕ}
    (hn : 2 ≤ n) (hnX : n ≤ X) :
    |A n - QuarterGap.ratio n| ≤ prefixError A X := by
  unfold prefixError
  exact Finset.single_le_sum (fun j _ => abs_nonneg (A j - QuarterGap.ratio j))
    (Finset.mem_Icc.mpr ⟨hn, hnX⟩)

theorem prefixError_zero (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (X : ℕ) : prefixError A X = 0 := by
  unfold prefixError
  apply Finset.sum_eq_zero
  intro n hn
  rw [hA n (Finset.mem_Icc.mp hn).1, sub_self, abs_zero]

/-- Iterated convergence supplies arbitrarily large outer levels with
a positive finite margin. It does not interchange the two limits. -/
theorem cofinal_positive (A : ℕ → ℝ) (h : HXYClosure A) :
    ∀ R : ℕ, ∃ X Y : ℕ, R ≤ X ∧ 0 < HXY A X Y := by
  obtain ⟨L, hinner, houter⟩ := h
  have he := (Metric.tendsto_nhds.mp houter) (1 / 4 : ℝ) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp he
  intro R
  let X := max R N
  have hX : dist (L X) 1 < (1 / 4 : ℝ) := hN X (le_max_right R N)
  have hlo : (3 / 4 : ℝ) < L X := by
    rw [Real.dist_eq] at hX
    have hh := (abs_lt.mp hX).1
    linarith
  have hy := (Metric.tendsto_nhds.mp (hinner X)) (1 / 4 : ℝ) (by norm_num)
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp hy
  have hy' : dist (HXY A X Y) (L X) < (1 / 4 : ℝ) := hY Y le_rfl
  rw [Real.dist_eq] at hy'
  have hl := (abs_lt.mp hy').1
  exact ⟨X, Y, le_max_left R N, by linarith⟩

theorem positive_forces_bounds (A : ℕ → ℝ) {X Y : ℕ}
    (h : 0 < HXY A X Y) :
    (X : ℝ) < finiteTrace A Y ∧
      ((X : ℝ) + 1) * prefixError A X < 1 := by
  have hF := trace_nonneg A Y
  have hD : 0 < 1 + finiteTrace A Y := by linarith
  have hX : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hpen : 0 ≤ ((X : ℝ) + 1) * prefixError A X :=
    mul_nonneg (by linarith) (prefixError_nonneg A X)
  unfold HXY at h
  have hquot : 0 < (finiteTrace A Y - (X : ℝ)) / (1 + finiteTrace A Y) :=
    lt_of_le_of_lt hpen (sub_pos.mp h)
  have hnum := (lt_div_iff₀ hD).mp hquot
  have hlt : (finiteTrace A Y - (X : ℝ)) / (1 + finiteTrace A Y) < 1 :=
    (div_lt_iff₀ hD).mpr (by linarith)
  exact ⟨by linarith, (sub_pos.mp h).trans hlt⟩

theorem exactReadout_of_HXY (A : ℕ → ℝ) (h : HXYClosure A) :
    ExactRatioReadout A := by
  intro n hn
  by_contra hne
  have hd : 0 < |A n - QuarterGap.ratio n| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / |A n - QuarterGap.ratio n|)
  obtain ⟨X, Y, hX, hpos⟩ := cofinal_positive A h (max k n)
  have hnX := (le_max_right k n).trans hX
  have hkX : (k : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast ((le_max_left k n).trans hX)
  have hbound := (positive_forces_bounds A hpos).2
  have hdE := error_le_prefix A hn hnX
  have hm := mul_le_mul_of_nonneg_left hdE
    (show 0 ≤ (X : ℝ) + 1 by positivity)
  have hk' : (1 : ℝ) < (k : ℝ) * |A n - QuarterGap.ratio n| :=
    (div_lt_iff₀ hd).mp hk
  have hkr : (k : ℝ) ≤ (X : ℝ) + 1 := by linarith
  have hm' := mul_le_mul_of_nonneg_right hkr hd.le
  linarith

theorem unboundedTrace_of_HXY (A : ℕ → ℝ) (h : HXYClosure A) :
    TraceUnbounded A := by
  intro B
  obtain ⟨R, hR⟩ := exists_nat_gt B
  obtain ⟨X, Y, hX, hp⟩ := cofinal_positive A h R
  have hRX : (R : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  exact ⟨Y, (hR.trans_le hRX).trans (positive_forces_bounds A hp).1⟩

/-- The converse uses monotonicity of the exact trace and an explicit
epsilon estimate at each fixed X. No uniformity in X is required. -/
theorem HXY_of_two_inputs (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (hT : TraceUnbounded A) : HXYClosure A := by
  refine ⟨fun _ => 1, ?_, tendsto_const_nhds⟩
  intro X
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨Y0, hY0⟩ := hT (((X : ℝ) + 1) / ε)
  apply Filter.eventually_atTop.mpr
  refine ⟨Y0, ?_⟩
  intro Y hY
  have hF := trace_nonneg A Y
  have hD : 0 < 1 + finiteTrace A Y := by linarith
  have hX : 0 ≤ (X : ℝ) + 1 := by positivity
  have hmon := finiteTrace_mono A hA hY
  have hlarge : (X : ℝ) + 1 < ε * (1 + finiteTrace A Y) := by
    have h0 := (div_lt_iff₀ hε).mp hY0
    have h1 := mul_le_mul_of_nonneg_left hmon hε.le
    linarith
  have heq : HXY A X Y - 1 = -(((X : ℝ) + 1) / (1 + finiteTrace A Y)) := by
    unfold HXY
    rw [prefixError_zero A hA X, mul_zero, sub_zero]
    field_simp [hD.ne'] <;> ring
  rw [Real.dist_eq, heq, abs_neg, abs_of_nonneg (div_nonneg hX hD.le)]
  exact (div_lt_iff₀ hD).mpr hlarge

theorem HXY_IFF_TWO_INPUTS (A : ℕ → ℝ) :
    HXYClosure A ↔ ExactRatioReadout A ∧ TraceUnbounded A :=
  ⟨fun h => ⟨exactReadout_of_HXY A h, unboundedTrace_of_HXY A h⟩,
    fun h => HXY_of_two_inputs A h.1 h.2⟩

theorem HXY_TPC_CONDITIONAL (A : ℕ → ℝ) (h : HXYClosure A) :
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture :=
  TRACE_GP_GGH_TPC_CONDITIONAL A
    (exactReadout_of_HXY A h) (unboundedTrace_of_HXY A h)

/-- The existential HXY assumption has exactly TPC strength. -/
theorem TPC_IFF_EXISTS_HXY_CLOSURE :
    TwinPrimeConjecture ↔ ∃ A : ℕ → ℝ, HXYClosure A := by
  constructor
  · intro ht
    have hA : ExactRatioReadout QuarterGap.ratio := fun _ _ => rfl
    exact ⟨QuarterGap.ratio, HXY_of_two_inputs QuarterGap.ratio hA
      (UNBOUNDED_TRACE_OF_TPC QuarterGap.ratio hA ht)⟩
  · rintro ⟨A, h⟩
    exact (HXY_TPC_CONDITIONAL A h).2.2

end AttackOnTPC.HXY
