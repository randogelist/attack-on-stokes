import AttackOnTPC.AxiomaticTraceCore

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open AttackOnTPC.TraceReceiver

namespace AttackOnTPC.UnifiedTrace

/-! Exact scalar unification of the two previously compiled trace inputs.
This is a conditional receiving theorem, not a proof of the unified
certificate or an identification of an actual AHVRPNT/HVR readout. -/

def prefixDefect (A : ℕ → ℝ) (R : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 R, |A n - QuarterGap.ratio n|

def unifiedMargin (A : ℕ → ℝ) (R X : ℕ) : ℝ :=
  finiteTrace A X - (R : ℝ) -
    ((R : ℝ) + 1) * (1 + |finiteTrace A X|) * prefixDefect A R

/-- One scalar inequality at every requested level. -/
def UnifiedTraceCertificate (A : ℕ → ℝ) : Prop :=
  ∀ R : ℕ, ∃ X : ℕ, 0 ≤ unifiedMargin A R X

theorem prefixDefect_nonneg (A : ℕ → ℝ) (R : ℕ) :
    0 ≤ prefixDefect A R := by
  unfold prefixDefect
  exact Finset.sum_nonneg (fun n _ => abs_nonneg (A n - QuarterGap.ratio n))

theorem defect_le_prefix (A : ℕ → ℝ) {R n : ℕ}
    (hn : 2 ≤ n) (hnR : n ≤ R) :
    |A n - QuarterGap.ratio n| ≤ prefixDefect A R := by
  unfold prefixDefect
  exact Finset.single_le_sum
    (fun m _ => abs_nonneg (A m - QuarterGap.ratio m))
    (Finset.mem_Icc.mpr ⟨hn, hnR⟩)

theorem prefixDefect_eq_zero (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (R : ℕ) : prefixDefect A R = 0 := by
  unfold prefixDefect
  apply Finset.sum_eq_zero
  intro n hn
  rw [hA n (Finset.mem_Icc.mp hn).1, sub_self, abs_zero]

/-- Positivity forces both trace growth and a scale-dependent strict
defect bound. No sign hypothesis on the supplied readout is needed. -/
theorem margin_forces_bounds (A : ℕ → ℝ) {R X : ℕ}
    (h : 0 ≤ unifiedMargin A R X) :
    (R : ℝ) ≤ finiteTrace A X ∧
      ((R : ℝ) + 1) * prefixDefect A R < 1 := by
  have hE := prefixDefect_nonneg A R
  have hR : 0 ≤ (R : ℝ) := Nat.cast_nonneg _
  have hRp : 0 < (R : ℝ) + 1 := by linarith
  have hF : 0 < 1 + |finiteTrace A X| := by positivity
  have hpen : 0 ≤ ((R : ℝ) + 1) * (1 + |finiteTrace A X|) *
      prefixDefect A R :=
    mul_nonneg (mul_nonneg hRp.le hF.le) hE
  unfold unifiedMargin at h
  refine ⟨by linarith, ?_⟩
  by_contra hb
  have hb' : (1 : ℝ) ≤ ((R : ℝ) + 1) * prefixDefect A R :=
    le_of_not_gt hb
  have hm := mul_le_mul_of_nonneg_right hb' hF.le
  have heq : (((R : ℝ) + 1) * prefixDefect A R) *
      (1 + |finiteTrace A X|) =
      ((R : ℝ) + 1) * (1 + |finiteTrace A X|) * prefixDefect A R := by
    ring
  rw [heq, one_mul] at hm
  linarith [le_abs_self (finiteTrace A X)]

/-- An arbitrarily small bound on a nonnegative prefix defect forces
each fixed coordinate to equal the literal von Mangoldt ratio. -/
theorem exactReadout_of_unified (A : ℕ → ℝ)
    (h : UnifiedTraceCertificate A) : ExactRatioReadout A := by
  intro n hn
  by_contra hne
  have hd : 0 < |A n - QuarterGap.ratio n| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / |A n - QuarterGap.ratio n|)
  let R := max k n
  obtain ⟨X, hX⟩ := h R
  have hbound := (margin_forces_bounds A hX).2
  have hdE : |A n - QuarterGap.ratio n| ≤ prefixDefect A R :=
    defect_le_prefix A hn (le_max_right k n)
  have hkR : (k : ℝ) ≤ (R : ℝ) := by
    exact_mod_cast (show k ≤ R from le_max_left k n)
  have hRp : 0 ≤ (R : ℝ) + 1 := by positivity
  have hm := mul_le_mul_of_nonneg_left hdE hRp
  have hk' : (1 : ℝ) < (k : ℝ) * |A n - QuarterGap.ratio n| :=
    (div_lt_iff₀ hd).mp hk
  have hkr : (k : ℝ) ≤ (R : ℝ) + 1 := by linarith
  have hm' := mul_le_mul_of_nonneg_right hkr hd.le
  linarith

theorem traceUnbounded_of_unified (A : ℕ → ℝ)
    (h : UnifiedTraceCertificate A) : TraceUnbounded A := by
  intro B
  obtain ⟨R, hR⟩ := exists_nat_gt B
  obtain ⟨X, hX⟩ := h R
  exact ⟨X, hR.trans_le (margin_forces_bounds A hX).1⟩

theorem unified_of_two_inputs (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    (hT : TraceUnbounded A) : UnifiedTraceCertificate A := by
  intro R
  obtain ⟨X, hX⟩ := hT (R : ℝ)
  refine ⟨X, ?_⟩
  unfold unifiedMargin
  rw [prefixDefect_eq_zero A hA R, mul_zero, sub_zero]
  exact sub_nonneg.mpr hX.le

theorem UNIFIED_CERTIFICATE_IFF_TWO_INPUTS (A : ℕ → ℝ) :
    UnifiedTraceCertificate A ↔ ExactRatioReadout A ∧ TraceUnbounded A :=
  ⟨fun h => ⟨exactReadout_of_unified A h, traceUnbounded_of_unified A h⟩,
    fun h => unified_of_two_inputs A h.1 h.2⟩

/-- Equivalent scalar Gram-square formulation. -/
def UnifiedGramCertificate (A : ℕ → ℝ) : Prop :=
  ∀ R : ℕ, ∃ X : ℕ, ∃ b : ℝ, unifiedMargin A R X = b ^ 2

theorem UNIFIED_GRAM_IFF_TRACE (A : ℕ → ℝ) :
    UnifiedGramCertificate A ↔ UnifiedTraceCertificate A := by
  constructor
  · intro h R
    obtain ⟨X, b, hb⟩ := h R
    exact ⟨X, by rw [hb]; exact sq_nonneg b⟩
  · intro h R
    obtain ⟨X, hX⟩ := h R
    exact ⟨X, Real.sqrt (unifiedMargin A R X), (Real.sq_sqrt hX).symm⟩

theorem UNIFIED_TPC_CONDITIONAL (A : ℕ → ℝ)
    (h : UnifiedTraceCertificate A) :
    GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture :=
  TRACE_GP_GGH_TPC_CONDITIONAL A
    (exactReadout_of_unified A h) (traceUnbounded_of_unified A h)

/-- When the sequence is existentially quantified, the certificate is
exactly TPC-equivalent. It must not be presented as a weaker theorem or
as independent evidence for TPC. -/
theorem TPC_IFF_EXISTS_UNIFIED_CERTIFICATE :
    TwinPrimeConjecture ↔ ∃ A : ℕ → ℝ, UnifiedTraceCertificate A := by
  constructor
  · intro ht
    have hA : ExactRatioReadout QuarterGap.ratio := fun _ _ => rfl
    exact ⟨QuarterGap.ratio, unified_of_two_inputs QuarterGap.ratio hA
      (UNBOUNDED_TRACE_OF_TPC QuarterGap.ratio hA ht)⟩
  · rintro ⟨A, h⟩
    exact (UNIFIED_TPC_CONDITIONAL A h).2.2

end AttackOnTPC.UnifiedTrace
