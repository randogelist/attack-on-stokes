import AttackOnTPC.WeilKernel

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology BigOperators
open LanglandsAssembly
open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.TraceReceiver
open AttackOnTPC.ShiftedHausdorff
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge

namespace AttackOnTPC.WeilShifted

/-! Finite signed moment margin. This uses the already compiled geometric
atom weights, so no simultaneous growing-cutoff estimates are needed. -/

def finiteMargin (A : ℕ → ℝ) (R N k : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), atomWeight A n *
    (edgeNode n ^ k - edgeNode R ^ k)

def CofinalFiniteMargin (A : ℕ → ℝ) : Prop :=
  ∀ R : ℕ, 2 ≤ R → ∃ N k : ℕ, R ≤ N ∧ 1 ≤ k ∧ 0 < finiteMargin A R N k

theorem edgeNode_strict {R n : ℕ} (hR : 2 ≤ R) (hn : R < n) :
    edgeNode R < edgeNode n := by
  have hRpos : 0 < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hRn : (R : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := one_div_lt_one_div_of_lt hRpos hRn
  unfold edgeNode
  rw [max_eq_left hR, max_eq_left (show 2 ≤ n by omega)]
  linarith

theorem finiteMargin_nonpos_of_empty_tail (A : ℕ → ℝ)
    (hA : ExactRatioReadout A) (R N k : ℕ)
    (hEmpty : ∀ n : ℕ, R < n → ¬ TwinAt n) :
    finiteMargin A R N k ≤ 0 := by
  unfold finiteMargin
  apply Finset.sum_nonpos
  intro n _
  by_cases h : n ≤ R
  · have hp := pow_le_pow_left₀ (edgeNode_bounds n).1 (edgeNode_mono h) k
    exact mul_nonpos_of_nonneg_of_nonpos (weight_bounds A hA n).1 (sub_nonpos.mpr hp)
  · rw [weight_of_not_twin A hA (hEmpty n (lt_of_not_ge h)), zero_mul]

theorem twin_forces_finiteMargin (A : ℕ → ℝ) (hA : ExactRatioReadout A)
    {R n : ℕ} (hR : 2 ≤ R) (hn : R < n) (ht : TwinAt n) :
    ∃ k : ℕ, 1 ≤ k ∧ 0 < finiteMargin A R n k := by
  have hstrict := edgeNode_strict hR hn
  have htpos : 0 < edgeNode n := lt_of_le_of_lt (edgeNode_bounds R).1 hstrict
  have hwpos : 0 < atomWeight A n := by
    rw [weight_of_twin A hA ht]
    positivity
  let q := edgeNode R / edgeNode n
  have hq0 : 0 ≤ q := div_nonneg (edgeNode_bounds R).1 htpos.le
  have hq1 : q < 1 := (div_lt_iff₀ htpos).2 (by simpa using hstrict)
  have hlim : Tendsto (fun k : ℕ => normalizer A * q^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => normalizer A) atTop (𝓝 (normalizer A))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  have he : ∀ᶠ k : ℕ in atTop, normalizer A * q^k < atomWeight A n :=
    (tendsto_order.1 hlim).2 _ hwpos
  obtain ⟨k, hk, hk1⟩ := (he.and (eventually_ge_atTop (1 : ℕ))).exists
  have hqpow : q^k * edgeNode n ^ k = edgeNode R ^ k := by
    dsimp [q]
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ htpos.ne')]
  have hsmall : normalizer A * edgeNode R ^ k < atomWeight A n * edgeNode n ^ k := by
    calc
      _ = (normalizer A * q^k) * edgeNode n ^ k := by rw [mul_assoc, hqpow]
      _ < _ := mul_lt_mul_of_pos_right hk (pow_pos htpos _)
  have hfirst : atomWeight A n * edgeNode n ^ k ≤
      ∑ j ∈ Finset.range (n + 1), atomWeight A j * edgeNode j ^ k :=
    Finset.single_le_sum (fun j _ => mul_nonneg (weight_bounds A hA j).1
      (pow_nonneg (edgeNode_bounds j).1 _)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have htotal : (∑ j ∈ Finset.range (n + 1), atomWeight A j) ≤ normalizer A :=
    (weight_summable A hA).sum_le_tsum _ (fun j _ => (weight_bounds A hA j).1)
  have hsecond := mul_le_mul_of_nonneg_right htotal (pow_nonneg (edgeNode_bounds R).1 k)
  rw [Finset.sum_mul] at hsecond
  refine ⟨k, hk1, ?_⟩
  unfold finiteMargin
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  linarith

theorem TPC_IFF_COFINAL_FINITE_MARGIN (A : ℕ → ℝ) (hA : ExactRatioReadout A) :
    TwinPrimeConjecture ↔ CofinalFiniteMargin A := by
  constructor
  · intro ht R hR
    obtain ⟨n, hn, htwin⟩ := ht (R + 1)
    have hlt : R < n := by omega
    obtain ⟨k, hk, hp⟩ := twin_forces_finiteMargin A hA hR hlt htwin
    exact ⟨n, k, hlt.le, hk, hp⟩
  · intro h B
    classical
    by_contra hnone
    let R := max B 2
    obtain ⟨N, k, _, _, hp⟩ := h R (le_max_right B 2)
    have hEmpty : ∀ n : ℕ, R < n → ¬ TwinAt n :=
      fun n hn ht => hnone ⟨n, (le_max_left B 2).trans hn.le, ht⟩
    exact (not_lt_of_ge (finiteMargin_nonpos_of_empty_tail A hA R N k hEmpty)) hp

private theorem gate_tendsto {u : ℕ → ℕ → ℝ} {A : ℕ → ℝ}
    (h : ∀ n, Tendsto (fun i : ℕ => u i n) atTop (𝓝 (A n))) (n : ℕ) :
    Tendsto (fun i : ℕ => primeGate (u i) n) atTop (𝓝 (primeGate A n)) := by
  by_cases hn : 2 ≤ n
  · simp only [primeGate, if_pos hn]
    have hc : Continuous (fun x : ℝ => max 0 (2 * x - 1)) := by fun_prop
    exact (hc.continuousAt (x := A n)).tendsto.comp (h n)
  · simp [primeGate, hn]

theorem finiteMargin_tendsto {u : ℕ → ℕ → ℝ} {A : ℕ → ℝ}
    (h : ∀ n, Tendsto (fun i : ℕ => u i n) atTop (𝓝 (A n)))
    (R N k : ℕ) :
    Tendsto (fun i : ℕ => finiteMargin (u i) R N k)
      atTop (𝓝 (finiteMargin A R N k)) := by
  unfold finiteMargin
  apply tendsto_finsetSum
  intro n _
  unfold atomWeight pairWeight
  exact (tendsto_const_nhds.mul ((gate_tendsto h n).mul (gate_tendsto h (n + 2)))).mul
    tendsto_const_nhds

def arithmeticMargin (M L R N k : ℕ) : ℝ :=
  finiteMargin (finiteReadout M L) R N k

def middleMargin (M R N k : ℕ) : ℝ :=
  finiteMargin (middleReadout M) R N k

theorem AHVRPNT_SHIFTED_MARGIN_INNER (hAHVR : AHVRPNT_UNCONDITIONAL)
    (M R N k : ℕ) :
    Tendsto (fun L : ℕ => arithmeticMargin M L R N k)
      atTop (𝓝 (middleMargin M R N k)) :=
  finiteMargin_tendsto (AHVRPNT_WEIL_INNER_LIMIT hAHVR M) R N k

theorem AHVRPNT_SHIFTED_MARGIN_OUTER (hS : ZeroKernelSummable)
    (R N k : ℕ) :
    Tendsto (fun M : ℕ => middleMargin M R N k)
      atTop (𝓝 (finiteMargin weilReadout R N k)) :=
  finiteMargin_tendsto (WEIL_READOUT_OUTER_LIMIT hS) R N k

/-- Literal cofinal positive ordered limit of the actual arithmetic
statistics. The inner limit is separate for each compact test. -/
def CofinalOrderedMargin : Prop :=
  ∀ R : ℕ, 2 ≤ R → ∃ N k : ℕ, R ≤ N ∧ 1 ≤ k ∧
    ∃ B : ℕ → ℝ, ∃ l : ℝ,
      (∀ M : ℕ, Tendsto (fun L : ℕ => arithmeticMargin M L R N k) atTop (𝓝 (B M))) ∧
      Tendsto B atTop (𝓝 l) ∧ 0 < l

theorem ORDERED_MARGIN_IFF_FINITE_MARGIN (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hS : ZeroKernelSummable) :
    CofinalOrderedMargin ↔ CofinalFiniteMargin weilReadout := by
  constructor
  · intro h R hR
    obtain ⟨N, k, hN, hk, B, l, hi, ho, hp⟩ := h R hR
    have he : B = fun M => middleMargin M R N k := by
      funext M
      exact tendsto_nhds_unique (hi M) (AHVRPNT_SHIFTED_MARGIN_INNER hAHVR M R N k)
    rw [he] at ho
    have hl := tendsto_nhds_unique ho (AHVRPNT_SHIFTED_MARGIN_OUTER hS R N k)
    exact ⟨N, k, hN, hk, hl ▸ hp⟩
  · intro h R hR
    obtain ⟨N, k, hN, hk, hp⟩ := h R hR
    exact ⟨N, k, hN, hk, fun M => middleMargin M R N k,
      finiteMargin weilReadout R N k,
      fun M => AHVRPNT_SHIFTED_MARGIN_INNER hAHVR M R N k,
      AHVRPNT_SHIFTED_MARGIN_OUTER hS R N k, hp⟩

theorem AHVRPNT_WEIL_SHIFTED_EDGE_EQUIVALENCE
    (hAHVR : AHVRPNT_UNCONDITIONAL) (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH) :
    TwinPrimeConjecture ↔ CofinalOrderedMargin :=
  (TPC_IFF_COFINAL_FINITE_MARGIN weilReadout (WEIL_EXACT_RATIO_READOUT hW hRH)).trans
    (ORDERED_MARGIN_IFF_FINITE_MARGIN hAHVR hS).symm

theorem AHVRPNT_WEIL_SHIFTED_EDGE_CERTIFICATE
    (U : UniversalCompletedLFamily) (C : PrincipalCoverage U)
    (hURH : UNIVERSAL_RH_PLUS U) (hAHVR : AHVRPNT_UNCONDITIONAL)
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hMargin : CofinalOrderedMargin) :
    ExactRatioReadout weilReadout ∧ EdgeSaturation weilReadout ∧
      HXY.HXYClosure weilReadout ∧ GPTailFloor ∧ GGHTailSaturation ∧ TwinPrimeConjecture := by
  have hRH := universal_to_principal U C hURH
  have hA := WEIL_EXACT_RATIO_READOUT hW hRH
  have ht := (AHVRPNT_WEIL_SHIFTED_EDGE_EQUIVALENCE hAHVR hS hW hRH).mpr hMargin
  have hE := EDGE_SATURATION_OF_TPC weilReadout hA ht
  exact ⟨hA, hE, SHIFTED_EDGE_GP_GGH_HXY_TPC weilReadout hA hE⟩

end AttackOnTPC.WeilShifted
