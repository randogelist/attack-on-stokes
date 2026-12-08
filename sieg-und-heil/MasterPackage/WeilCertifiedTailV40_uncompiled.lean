import MasterPackage.WeilPrimeWheelResidualV39_uncompiled
import AttackOnTPC.WeilKernel

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilCertifiedTailV40

open LanglandsAssembly.AHVRPNTSharpCutoff
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver
open LiteralPairGramV35
open WeilTwoPointGramV36
open WeilWheelSixCovarianceV37

attribute [local instance] Classical.propDecidable

/-!
# V40: quantitative one-sided Weil readout certificates

The existing literal Weil kernel has a common absolutely summable
zero-resolvent majorant. Its tail bounds every fixed-test readout error.
A tail budget need not be the exact tail; any certified upper bound is
sufficient.

Under the existing explicit-formula and principal-RH assumptions, a
lower enclosure of the normalized Mangoldt ratio strictly above 1/2
certifies primality, including exclusion of proper prime powers.

This produces cofinal finite certificates equivalent to TPC, with no
assumption of a positive normalized pair-correlation limit. It does NOT
supply cofinally many certificates or an effective zero-count bound.
No new axiom declarations. Prepared source, not native-checked.
-/

def zeroTailWeight (M : ℕ) (t : ℝ) : ℝ :=
  if (M : ℝ) < |t| then zeroKernelWeight t else 0

def zeroTail (M : ℕ) : ℝ := ∑' t : ℝ, zeroTailWeight M t

theorem zeroKernelWeight_nonneg (t : ℝ) : 0 ≤ zeroKernelWeight t := by
  unfold zeroKernelWeight
  positivity

theorem zeroTailWeight_bounds (M : ℕ) (t : ℝ) :
    0 ≤ zeroTailWeight M t ∧ zeroTailWeight M t ≤ zeroKernelWeight t := by
  unfold zeroTailWeight
  split_ifs
  · exact ⟨zeroKernelWeight_nonneg t, le_rfl⟩
  · exact ⟨le_rfl, zeroKernelWeight_nonneg t⟩

theorem zeroTailWeight_summable (hS : ZeroKernelSummable) (M : ℕ) :
    Summable (zeroTailWeight M) :=
  hS.of_nonneg_of_le (fun t => (zeroTailWeight_bounds M t).1)
    (fun t => (zeroTailWeight_bounds M t).2)

theorem zeroTail_nonneg (M : ℕ) : 0 ≤ zeroTail M :=
  tsum_nonneg (fun t => (zeroTailWeight_bounds M t).1)

/-- The majorant tail tends to zero without any uniform zero-count rate. -/
theorem ZERO_TAIL_TENDS_ZERO (hS : ZeroKernelSummable) :
    Tendsto zeroTail atTop (𝓝 0) := by
  have ht (t : ℝ) : Tendsto (fun M : ℕ => zeroTailWeight M t)
      atTop (𝓝 (0 : ℝ)) := by
    obtain ⟨N,hN⟩ := exists_nat_ge |t|
    have he : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop]
        (fun M => zeroTailWeight M t) := by
      filter_upwards [eventually_ge_atTop N] with M hM
      have hm : (N : ℝ) ≤ M := by exact_mod_cast hM
      simp [zeroTailWeight, not_lt_of_ge (hN.trans hm)]
    exact tendsto_const_nhds.congr' he
  have h := tendsto_tsum_of_dominated_convergence hS ht
    (Eventually.of_forall (fun M t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (zeroTailWeight_bounds M t).1]
      exact (zeroTailWeight_bounds M t).2))
  simpa only [zeroTail,tsum_zero] using h

theorem cutoff_bounds (M : ℕ) (t : ℝ) :
    0 ≤ compactCutoff (M : ℝ) t ∧ compactCutoff (M : ℝ) t ≤ 1 := by
  constructor
  · exact compactCutoff_nonneg _ _
  · change max 0 (min 1 ((M : ℝ)+1-|t|)) ≤ 1
    exact max_le_iff.mpr ⟨by norm_num,min_le_left _ _⟩

def fullZeroTerm (n : ℕ) (t : ℝ) : ℝ :=
  (multiplicity principal t : ℝ) * realTest n t

def cutoffZeroTerm (M n : ℕ) (t : ℝ) : ℝ :=
  (multiplicity principal t : ℝ) *
    (compactCutoff (M : ℝ) t * realTest n t)

theorem fullZeroTerm_abs_le (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    |fullZeroTerm n t| ≤ envelope n * zeroKernelWeight t := by
  unfold fullZeroTerm zeroKernelWeight
  have hm : 0 ≤ (multiplicity principal t : ℝ) := Nat.cast_nonneg _
  rw [abs_mul,abs_of_nonneg hm]
  calc
    _ ≤ (multiplicity principal t : ℝ)*(envelope n/(1+t^2)) :=
      mul_le_mul_of_nonneg_left (REAL_TEST_RESOLVENT_BOUND hn t) hm
    _ = _ := by ring

theorem fullZeroTerm_summable (hS : ZeroKernelSummable)
    (n : ℕ) (hn : 2 ≤ n) : Summable (fullZeroTerm n) := by
  apply (hS.mul_left (envelope n)).of_norm_bounded
  intro t
  rw [Real.norm_eq_abs]
  exact fullZeroTerm_abs_le n hn t

theorem cutoffZeroTerm_summable (hS : ZeroKernelSummable)
    (M n : ℕ) (hn : 2 ≤ n) : Summable (cutoffZeroTerm M n) := by
  apply (hS.mul_left (envelope n)).of_norm_bounded
  intro t
  rw [Real.norm_eq_abs]
  have hc := cutoff_bounds M t
  have he : cutoffZeroTerm M n t =
      compactCutoff (M : ℝ) t*fullZeroTerm n t := by
    unfold cutoffZeroTerm fullZeroTerm
    ring
  rw [he,abs_mul,abs_of_nonneg hc.1]
  exact (mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _)).trans
    (by simpa only [one_mul] using fullZeroTerm_abs_le n hn t)

theorem zeroTerm_difference_le_tail (M n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    |fullZeroTerm n t-cutoffZeroTerm M n t| ≤
      envelope n*zeroTailWeight M t := by
  have hc := cutoff_bounds M t
  by_cases ht : (M : ℝ) < |t|
  · rw [show fullZeroTerm n t-cutoffZeroTerm M n t =
      (1-compactCutoff (M : ℝ) t)*fullZeroTerm n t by
        unfold fullZeroTerm cutoffZeroTerm; ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hc.2),
      zeroTailWeight,if_pos ht]
    have hle : 1-compactCutoff (M : ℝ) t ≤ 1 := by linarith [hc.1]
    exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans
      (by simpa only [one_mul] using fullZeroTerm_abs_le n hn t)
  · have hc1 := compactCutoff_eq_one (M : ℝ) t
      (abs_le.mp (le_of_not_gt ht))
    simp [fullZeroTerm,cutoffZeroTerm,hc1,zeroTailWeight,ht]

/-- The actual truncated zero statistic has a certified absolute error bound. -/
theorem WEIL_ZERO_STATISTIC_TAIL_BOUND (hS : ZeroKernelSummable)
    (M n : ℕ) (hn : 2 ≤ n) :
    |spectralSum n-zeroStatistic principal (cutoffTest M n)| ≤
      envelope n*zeroTail M := by
  change |(∑' t : ℝ, fullZeroTerm n t)-
    (∑' t : ℝ, cutoffZeroTerm M n t)| ≤ envelope n*zeroTail M
  rw [← (fullZeroTerm_summable hS n hn).tsum_sub
    (cutoffZeroTerm_summable hS M n hn)]
  have hs : HasSum (fun t : ℝ => envelope n*zeroTailWeight M t)
      (envelope n*zeroTail M) :=
    (zeroTailWeight_summable hS M).hasSum.mul_left _
  simpa only [Real.norm_eq_abs] using
    (tsum_of_norm_bounded
      (f := fun t : ℝ => fullZeroTerm n t-cutoffZeroTerm M n t)
      hs (fun t => by
        rw [Real.norm_eq_abs]
        exact zeroTerm_difference_le_tail M n hn t))

/-- The normalized error factor is nonnegative on the actual prime domain. -/
def ratioTailFactor (n : ℕ) : ℝ := readoutScale n*envelope n

theorem ratioTailFactor_nonneg (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ ratioTailFactor n := by
  have hl : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<n by omega))
  unfold ratioTailFactor readoutScale
  exact mul_nonneg (by positivity) (envelope_nonneg hn)

theorem WEIL_MIDDLE_READOUT_TAIL_BOUND (hS : ZeroKernelSummable)
    (M n : ℕ) (hn : 2 ≤ n) :
    |middleReadout M n-weilReadout n| ≤ ratioTailFactor n*zeroTail M := by
  have hl : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hs : 0 ≤ readoutScale n := by unfold readoutScale; positivity
  unfold middleReadout weilReadout ratioTailFactor
  rw [if_pos hn,if_pos hn,
    show readoutScale n*(correction n-zeroStatistic principal (cutoffTest M n))-
      readoutScale n*(correction n-spectralSum n) =
      readoutScale n*(spectralSum n-zeroStatistic principal (cutoffTest M n)) by ring,
    abs_mul,abs_of_nonneg hs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (WEIL_ZERO_STATISTIC_TAIL_BOUND hS M n hn) hs

/-- An externally certified upper bound for the actual zero-tail majorant. -/
def TailBudgetSound (B : ℕ → ℝ) : Prop :=
  ∀ M : ℕ, zeroTail M ≤ B M

def lowerRatio (B : ℕ → ℝ) (M n : ℕ) : ℝ :=
  middleReadout M n-ratioTailFactor n*B M

theorem LOWER_RATIO_SOUND (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (B : ℕ → ℝ) (hB : TailBudgetSound B)
    (M n : ℕ) (hn : 2 ≤ n) :
    lowerRatio B M n ≤ AttackOnTPC.QuarterGap.ratio n := by
  have he := WEIL_MIDDLE_READOUT_TAIL_BOUND hS M n hn
  have hscale := mul_le_mul_of_nonneg_left (hB M)
    (ratioTailFactor_nonneg n hn)
  have he' := (le_abs_self (middleReadout M n-weilReadout n)).trans
    (he.trans hscale)
  rw [WEIL_EXACT_RATIO_READOUT hW hRH n hn] at he'
  unfold lowerRatio
  linarith only [he']

/-- The lower enclosure converges at each fixed coordinate under a vanishing
    sound tail budget. The zero-count rate need not be supplied here. -/
theorem LOWER_RATIO_TENDS_EXACT (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (B : ℕ → ℝ) (hB0 : Tendsto B atTop (𝓝 0))
    (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (fun M => lowerRatio B M n) atTop
      (𝓝 (AttackOnTPC.QuarterGap.ratio n)) := by
  have h := (WEIL_READOUT_OUTER_LIMIT hS n).sub (hB0.const_mul (ratioTailFactor n))
  simpa only [lowerRatio,mul_zero,sub_zero,
    WEIL_EXACT_RATIO_READOUT hW hRH n hn] using h

def CertifiedPrimeAt (B : ℕ → ℝ) (M n : ℕ) : Prop :=
  2 ≤ n ∧ (1/2 : ℝ) < lowerRatio B M n

def CertifiedTwinAt (B : ℕ → ℝ) (M n : ℕ) : Prop :=
  CertifiedPrimeAt B M n ∧ CertifiedPrimeAt B M (n+2)

/-- The strict half-log threshold gives soundness for every finite certificate. -/
theorem CERTIFIED_PRIME_SOUND (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (B : ℕ → ℝ) (hB : TailBudgetSound B)
    (M n : ℕ) (h : CertifiedPrimeAt B M n) : n.Prime :=
  (AttackOnTPC.QuarterGap.prime_iff_half_lt_ratio h.1).mpr
    (h.2.trans_le (LOWER_RATIO_SOUND hS hW hRH B hB M n h.1))

theorem CERTIFIED_TWIN_SOUND (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (B : ℕ → ℝ) (hB : TailBudgetSound B)
    (M n : ℕ) (h : CertifiedTwinAt B M n) : AttackOnTPC.TwinAt n :=
  ⟨CERTIFIED_PRIME_SOUND hS hW hRH B hB M n h.1,
    CERTIFIED_PRIME_SOUND hS hW hRH B hB M (n+2) h.2⟩

/-- Every actual prime eventually has a positive lower certificate. -/
theorem CERTIFIED_PRIME_EVENTUALLY_COMPLETE (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (B : ℕ → ℝ) (hB0 : Tendsto B atTop (𝓝 0))
    (n : ℕ) (hp : n.Prime) :
    ∀ᶠ M : ℕ in atTop, CertifiedPrimeAt B M n := by
  have h := LOWER_RATIO_TENDS_EXACT hS hW hRH B hB0 n hp.two_le
  rw [AttackOnTPC.QuarterGap.ratio_eq_one_of_prime hp] at h
  exact ((tendsto_order.1 h).1 (1/2) (by norm_num)).mono
    (fun _ hM => ⟨hp.two_le,hM⟩)

theorem CERTIFIED_TWIN_EVENTUALLY_COMPLETE (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (B : ℕ → ℝ) (hB0 : Tendsto B atTop (𝓝 0))
    (n : ℕ) (hp : AttackOnTPC.TwinAt n) :
    ∀ᶠ M : ℕ in atTop, CertifiedTwinAt B M n :=
  (CERTIFIED_PRIME_EVENTUALLY_COMPLETE hS hW hRH B hB0 n hp.1).and
    (CERTIFIED_PRIME_EVENTUALLY_COMPLETE hS hW hRH B hB0 (n+2) hp.2)

/-- The finite certificate criterion has exactly TPC strength. It requires
    unbounded starts, not positive normalized log density. -/
def CofinalCertifiedTwins (B : ℕ → ℝ) : Prop :=
  ∀ R : ℕ, ∃ n M : ℕ, R ≤ n ∧ CertifiedTwinAt B M n

theorem TPC_IFF_COFINAL_CERTIFIED_WEIL_TWINS
    (hS : ZeroKernelSummable) (hW : WeilBandFormula)
    (hRH : PrincipalStripRH) (B : ℕ → ℝ)
    (hB : TailBudgetSound B) (hB0 : Tendsto B atTop (𝓝 0)) :
    AttackOnTPC.TwinPrimeConjecture ↔ CofinalCertifiedTwins B := by
  constructor
  · intro ht R
    obtain ⟨n,hn,hp⟩ := ht R
    obtain ⟨M,hM⟩ := (CERTIFIED_TWIN_EVENTUALLY_COMPLETE
      hS hW hRH B hB0 n hp).exists
    exact ⟨n,M,hn,hM⟩
  · intro ht R
    obtain ⟨n,M,hn,hM⟩ := ht R
    exact ⟨n,hn,CERTIFIED_TWIN_SOUND hS hW hRH B hB M n hM⟩

/-- The exact zero tail is one sound vanishing budget. This is a mathematical
    instance, not a finite numerical implementation of the tail. -/
theorem TPC_IFF_EXACT_TAIL_CERTIFICATES (hS : ZeroKernelSummable)
    (hW : WeilBandFormula) (hRH : PrincipalStripRH) :
    AttackOnTPC.TwinPrimeConjecture ↔ CofinalCertifiedTwins zeroTail :=
  TPC_IFF_COFINAL_CERTIFIED_WEIL_TWINS hS hW hRH zeroTail
    (fun _ => le_rfl) (ZERO_TAIL_TENDS_ZERO hS)

end MasterPackage.WeilCertifiedTailV40

#print axioms MasterPackage.WeilCertifiedTailV40.ZERO_TAIL_TENDS_ZERO
#print axioms MasterPackage.WeilCertifiedTailV40.WEIL_ZERO_STATISTIC_TAIL_BOUND
#print axioms MasterPackage.WeilCertifiedTailV40.WEIL_MIDDLE_READOUT_TAIL_BOUND
#print axioms MasterPackage.WeilCertifiedTailV40.CERTIFIED_TWIN_SOUND
#print axioms MasterPackage.WeilCertifiedTailV40.TPC_IFF_COFINAL_CERTIFIED_WEIL_TWINS
