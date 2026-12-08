import MasterPackage.WeilQuantitativeHeightV41_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.WeilUniformCertificateHeightV41

open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open AttackOnTPC.UniversalShiftedEdge
open AttackOnTPC.TraceReceiver
open WeilCertifiedTailV40
open WeilQuantitativeHeightV41

/-!
# V41: uniform quadratic height for literal finite Weil certificates

The adjacent logarithmic gaps are bounded explicitly. The common
spectral height H(X)=(X+2)^2 controls every coordinate n in [2,X+2]
using the explicit logarithmic zero-count budget from V41.

The finite classifier is sound for every positive height with a sound
tail bound, and complete over the entire window at sufficiently large
X under the named classical premises.

A second classifier subtracts a certified numerical readout error.
It still requires independently certified zero locations, multiplicities,
completeness of the zero list and the archimedean correction. No
implementation of those numerical certificates or new twin primes is
claimed. Prepared uncompiled source.
-/

/-- Elementary two-sided log difference, obtained without calculus. -/
theorem log_gap_bounds {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    (x-y)/x ≤ Real.log x-Real.log y ∧
      Real.log x-Real.log y ≤ (x-y)/y := by
  have hx : 0 < x := hy.trans_le hxy
  have hr : 0 < x/y := div_pos hx hy
  have hl := Real.one_sub_inv_le_log_of_pos hr
  have hu := Real.log_le_sub_one_of_pos hr
  rw [Real.log_div hx.ne' hy.ne'] at hl hu
  have he₁ : 1-(x/y)⁻¹ = (x-y)/x := by
    field_simp [hx.ne',hy.ne'] <;> ring
  have he₂ : x/y-1 = (x-y)/y := by
    field_simp [hy.ne'] <;> ring
  rw [he₁] at hl
  rw [he₂] at hu
  exact ⟨hl,hu⟩

/-- All isolation bands have an explicit positive radius and a uniform
    upper radius bound. The lower bound is the one needed for the tail. -/
theorem ISOLATION_RADIUS_EXPLICIT_BOUNDS
    (n : ℕ) (hn : 2 ≤ n) :
    1/(2*((n : ℝ)+1)) ≤ isolationRadius n ∧ isolationRadius n ≤ 1 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hleft := log_gap_bounds (x := (n : ℝ)) (y := (n : ℝ)-1)
    (by linarith) (by linarith)
  have hright := log_gap_bounds (x := (n : ℝ)+1) (y := (n : ℝ))
    hnpos (by linarith)
  have hsub : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hadd : ((n+1 : ℕ) : ℝ) = (n : ℝ)+1 := by push_cast; ring
  have hrec : 1/((n : ℝ)+1) ≤ 1/(n : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hnpos (by linarith)
  have hl : 1/((n : ℝ)+1) ≤ frequency n-frequency (n-1) := by
    unfold frequency
    rw [hsub]
    apply hrec.trans
    simpa only [sub_sub_cancel] using hleft.1
  have hr : 1/((n : ℝ)+1) ≤ frequency (n+1)-frequency n := by
    unfold frequency
    rw [hadd]
    simpa only [add_sub_cancel_left] using hright.1
  have hru : frequency (n+1)-frequency n ≤ 1 := by
    unfold frequency
    rw [hadd]
    have h := hright.2
    have hu : 1/(n : ℝ) ≤ 1 := (div_le_iff₀ hnpos).2 (by linarith)
    exact (by simpa only [add_sub_cancel_left] using h : _ ≤ 1/(n : ℝ)).trans hu
  unfold isolationRadius
  constructor
  · have hm := le_min hl hr
    have he : 1/(2*((n : ℝ)+1)) = (1/((n : ℝ)+1))/2 := by ring
    rw [he]
    exact div_le_div_of_nonneg_right hm (by norm_num)
  · have hm := min_le_right (frequency n-frequency (n-1))
      (frequency (n+1)-frequency n)
    linarith

/-- Exact scalar factor from the existing normalized Weil test. -/
theorem ratioTailFactor_eq
    (n : ℕ) (hn : 2 ≤ n) :
    ratioTailFactor n =
      Real.sqrt (n : ℝ)/Real.log (n : ℝ)*
        (isolationRadius n+4/isolationRadius n) := by
  have hd := radius_pos hn
  have hl : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1<n by omega))
  unfold ratioTailFactor readoutScale envelope
  field_simp [Real.pi_ne_zero,hd.ne',hl.ne'] <;> ring

theorem RATIO_TAIL_FACTOR_EXPLICIT_BOUND
    (n : ℕ) (hn : 2 ≤ n) :
    ratioTailFactor n ≤
      9*((n : ℝ)+1)*Real.sqrt (n : ℝ)/Real.log (n : ℝ) := by
  have hd := radius_pos hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n : ℝ)+1 := by linarith
  have hl : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by linarith)
  have h := ISOLATION_RADIUS_EXPLICIT_BOUNDS n hn
  have hprod := (div_le_iff₀ (show 0 < 2*((n : ℝ)+1) by positivity)).mp h.1
  have hdrec : 4/isolationRadius n ≤ 8*((n : ℝ)+1) := by
    apply (div_le_iff₀ hd).2
    nlinarith only [hprod]
  have hsum : isolationRadius n+4/isolationRadius n ≤ 9*((n : ℝ)+1) := by
    linarith only [h.2,hdrec,hnR]
  rw [ratioTailFactor_eq n hn]
  calc
    _ ≤ Real.sqrt (n : ℝ)/Real.log (n : ℝ)*(9*((n : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- Uniform envelope for all coefficient indices n up to X+2. -/
def windowFactorBound (X : ℕ) : ℝ :=
  9*((X : ℝ)+3)*Real.sqrt ((X : ℝ)+2)/Real.log 2

theorem WINDOW_FACTOR_BOUND
    (X n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X+2) :
    ratioTailFactor n ≤ windowFactorBound X := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnXr : (n : ℝ) ≤ (X : ℝ)+2 := by exact_mod_cast hnX
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ)<2) hnR
  have hnum :
      9*((n : ℝ)+1)*Real.sqrt (n : ℝ) ≤
        9*((X : ℝ)+3)*Real.sqrt ((X : ℝ)+2) := by
    have h1 : 9*((n : ℝ)+1) ≤ 9*((X : ℝ)+3) := by linarith
    exact mul_le_mul h1 (Real.sqrt_le_sqrt hnXr)
      (Real.sqrt_nonneg _) (by positivity)
  have hnum0 : 0 ≤ 9*((X : ℝ)+3)*Real.sqrt ((X : ℝ)+2) := by positivity
  calc
    _ ≤ 9*((n : ℝ)+1)*Real.sqrt (n : ℝ)/Real.log (n : ℝ) :=
      RATIO_TAIL_FACTOR_EXPLICIT_BOUND n hn
    _ ≤ 9*((X : ℝ)+3)*Real.sqrt ((X : ℝ)+2)/Real.log (n : ℝ) :=
      div_le_div_of_nonneg_right hnum (hlog2.le.trans hlog)
    _ ≤ windowFactorBound X := div_le_div_of_nonneg_left hnum0 hlog2 hlog

def commonHeight (X : ℕ) : ℕ := (X+2)^2

theorem commonHeight_pos (X : ℕ) : 0 < commonHeight X := by
  unfold commonHeight
  positivity

def windowTailError (C : ℝ) (X : ℕ) : ℝ :=
  windowFactorBound X*logarithmicTailBudget C (commonHeight X)

theorem windowTailError_formula (C : ℝ) (X : ℕ) :
    windowTailError C X =
      (9*((X : ℝ)+3)*Real.sqrt ((X : ℝ)+2)/Real.log 2) *
      (4*C*Real.log (8*((X : ℝ)+2)^2)/((X : ℝ)+2)^2) := by
  unfold windowTailError windowFactorBound logarithmicTailBudget
  rw [if_neg (commonHeight_pos X).ne']
  unfold commonHeight
  push_cast
  rfl

theorem WINDOW_TAIL_ERROR_NONNEG (C : ℝ) (hC : 0 ≤ C) (X : ℕ) :
    0 ≤ windowTailError C X := by
  rw [windowTailError_formula]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 2 ≤ (X : ℝ)+2 := by positivity
  have hlog : 0 ≤ Real.log (8*((X : ℝ)+2)^2) :=
    Real.log_nonneg (by nlinarith [sq_nonneg ((X : ℝ)+2)])
  positivity

/-- The conservative uniform error has order log(X)/sqrt(X). -/
theorem WINDOW_TAIL_ERROR_LE_ASYMPTOTIC_ENVELOPE
    (C : ℝ) (hC : 0 ≤ C) (X : ℕ) :
    windowTailError C X ≤
      (72*C/Real.log 2)*
        (Real.log 8/Real.sqrt ((X : ℝ)+2) +
          2*(Real.log ((X : ℝ)+2)/Real.sqrt ((X : ℝ)+2))) := by
  let y : ℝ := (X : ℝ)+2
  let s : ℝ := Real.sqrt y
  have hy2 : 2 ≤ y := by dsimp [y]; positivity
  have hy : 0 < y := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 hy
  have hsq : s^2=y := Real.sq_sqrt hy.le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 ≤ Real.log (8*y^2) := Real.log_nonneg (by nlinarith)
  have hB : 0 ≤ 4*C*Real.log (8*y^2)/y^2 := by positivity
  rw [windowTailError_formula]
  change (9*(y+1)*s/Real.log 2)*(4*C*Real.log (8*y^2)/y^2) ≤
    (72*C/Real.log 2)*(Real.log 8/s+2*(Real.log y/s))
  have hnum : 9*(y+1)*s ≤ 9*(2*y)*s :=
    mul_le_mul_of_nonneg_right (by linarith) hs.le
  calc
    _ ≤ (9*(2*y)*s/Real.log 2)*(4*C*Real.log (8*y^2)/y^2) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hnum hl2.le) hB
    _ = _ := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hy.ne'),Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      have hscale : y*s/y^2 = 1/s := by
        rw [← hsq]
        field_simp [hs.ne'] <;> ring
      calc
        _ = (72*C/Real.log 2)*(Real.log 8+2*Real.log y)*(y*s/y^2) := by ring
        _ = _ := by rw [hscale]; ring

/-- In particular, the squared arithmetic cutoff suffices asymptotically. -/
theorem QUADRATIC_HEIGHT_UNIFORM_ERROR_TENDS_ZERO
    (C : ℝ) (hC : 0 ≤ C) :
    Tendsto (windowTailError C) atTop (𝓝 0) := by
  have hy : Tendsto (fun X : ℕ => (X : ℝ)+2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hs := Real.tendsto_sqrt_atTop.comp hy
  have hconst : Tendsto (fun X : ℕ => Real.log 8/Real.sqrt ((X : ℝ)+2))
      atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hs).const_mul (Real.log 8)
    simpa [Function.comp_def,div_eq_mul_inv,mul_zero] using h
  have hlog : Tendsto (fun X : ℕ =>
      Real.log ((X : ℝ)+2)/Real.sqrt ((X : ℝ)+2)) atTop (𝓝 0) := by
    have h := ((Real.isLittleO_log_rpow_atTop
      (r := (1/2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero).comp hy
    simpa [Function.comp_def,Real.sqrt_eq_rpow] using h
  have hu := (hconst.add (hlog.const_mul (2 : ℝ))).const_mul
    (72*C/Real.log 2)
  apply squeeze_zero (WINDOW_TAIL_ERROR_NONNEG C hC)
    (WINDOW_TAIL_ERROR_LE_ASYMPTOTIC_ENVELOPE C hC)
  simpa only [mul_zero,add_zero] using hu

theorem LOG_BUDGET_NONNEG_AT_HEIGHT
    (hS : ZeroKernelSummable) (C : ℝ) (hCount : ExplicitZeroCountBound C)
    (M : ℕ) : 0 ≤ logarithmicTailBudget C M :=
  (zeroTail_nonneg M).trans (LOGARITHMIC_TAIL_BUDGET_SOUND hS C hCount M)

/-- The uniform window error bounds the actual coordinate enclosure width. -/
theorem UNIFORM_WINDOW_RATIO_ERROR
    (hS : ZeroKernelSummable) (C : ℝ) (hCount : ExplicitZeroCountBound C)
    (X n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X+2) :
    ratioTailFactor n*logarithmicTailBudget C (commonHeight X) ≤
      windowTailError C X :=
  mul_le_mul_of_nonneg_right (WINDOW_FACTOR_BOUND X n hn hnX)
    (LOG_BUDGET_NONNEG_AT_HEIGHT hS C hCount _)

/-- Finite completeness from a quantitative error less than one quarter. -/
theorem CERTIFIED_PRIME_OF_QUARTER_ERROR
    (hS : ZeroKernelSummable) (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (B : ℕ → ℝ) (hB : TailBudgetSound B)
    (M n : ℕ) (hp : n.Prime)
    (hSmall : ratioTailFactor n*B M < 1/4) :
    CertifiedPrimeAt B M n := by
  have hTail := WEIL_MIDDLE_READOUT_TAIL_BOUND hS M n hp.two_le
  have hBudget := mul_le_mul_of_nonneg_left (hB M)
    (ratioTailFactor_nonneg n hp.two_le)
  have h := (neg_le_abs (middleReadout M n-weilReadout n)).trans
    (hTail.trans hBudget)
  rw [WEIL_EXACT_RATIO_READOUT hW hRH n hp.two_le,
    AttackOnTPC.QuarterGap.ratio_eq_one_of_prime hp] at h
  refine ⟨hp.two_le,?_⟩
  unfold lowerRatio
  linarith only [h,hSmall]

/-- At sufficiently large X the same height certifies every prime in the
    finite window and never certifies a composite. -/
theorem QUADRATIC_HEIGHT_CLASSIFIES_WHOLE_WINDOW
    (hS : ZeroKernelSummable) (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (C : ℝ) (hC : 0 ≤ C) (hCount : ExplicitZeroCountBound C) :
    ∃ K : ℕ, ∀ X : ℕ, K ≤ X →
      ∀ n : ℕ, 2 ≤ n → n ≤ X+2 →
        (CertifiedPrimeAt (logarithmicTailBudget C) (commonHeight X) n ↔ n.Prime) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((tendsto_order.1 (QUADRATIC_HEIGHT_UNIFORM_ERROR_TENDS_ZERO C hC)).2
      (1/4) (by norm_num))
  refine ⟨K,?_⟩
  intro X hX n hn hnX
  have hB := LOGARITHMIC_TAIL_BUDGET_SOUND hS C hCount
  constructor
  · exact CERTIFIED_PRIME_SOUND hS hW hRH _ hB _ _
  · intro hp
    exact CERTIFIED_PRIME_OF_QUARTER_ERROR hS hW hRH _ hB _ _ hp
      ((UNIFORM_WINDOW_RATIO_ERROR hS C hCount X n hn hnX).trans_lt (hK X hX))

/-- The height no longer needs to be existentially selected separately
    for each certified pair. This is still a TPC-strength frontier. -/
def CofinalQuadraticHeightTwins (C : ℝ) : Prop :=
  ∀ R : ℕ, ∃ n : ℕ, R ≤ n ∧
    CertifiedTwinAt (logarithmicTailBudget C) (commonHeight n) n

theorem TPC_IFF_QUADRATIC_HEIGHT_TWIN_CERTIFICATES
    (hS : ZeroKernelSummable) (hW : WeilBandFormula) (hRH : PrincipalStripRH)
    (C : ℝ) (hC : 0 ≤ C) (hCount : ExplicitZeroCountBound C) :
    AttackOnTPC.TwinPrimeConjecture ↔ CofinalQuadraticHeightTwins C := by
  constructor
  · intro ht R
    obtain ⟨K,hK⟩ := QUADRATIC_HEIGHT_CLASSIFIES_WHOLE_WINDOW
      hS hW hRH C hC hCount
    obtain ⟨n,hn,hp⟩ := ht (max R K)
    have hKn := (le_max_right R K).trans hn
    exact ⟨n,(le_max_left R K).trans hn,
      (hK n hKn n hp.1.two_le (by omega)).mpr hp.1,
      (hK n hKn (n+2) hp.2.two_le le_rfl).mpr hp.2⟩
  · intro ht R
    obtain ⟨n,hn,hp⟩ := ht R
    exact ⟨n,hn,CERTIFIED_TWIN_SOUND hS hW hRH _
      (LOGARITHMIC_TAIL_BUDGET_SOUND hS C hCount) _ _ hp⟩

end MasterPackage.WeilUniformCertificateHeightV41

#print axioms MasterPackage.WeilUniformCertificateHeightV41.ISOLATION_RADIUS_EXPLICIT_BOUNDS
#print axioms MasterPackage.WeilUniformCertificateHeightV41.RATIO_TAIL_FACTOR_EXPLICIT_BOUND
#print axioms MasterPackage.WeilUniformCertificateHeightV41.QUADRATIC_HEIGHT_UNIFORM_ERROR_TENDS_ZERO
#print axioms MasterPackage.WeilUniformCertificateHeightV41.QUADRATIC_HEIGHT_CLASSIFIES_WHOLE_WINDOW
#print axioms MasterPackage.WeilUniformCertificateHeightV41.TPC_IFF_QUADRATIC_HEIGHT_TWIN_CERTIFICATES
