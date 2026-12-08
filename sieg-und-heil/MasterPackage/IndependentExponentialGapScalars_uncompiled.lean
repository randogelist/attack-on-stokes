import MasterPackage.IndependentRetainedDamping_uncompiled
import MasterPackage.IndependentLogGapMaster_uncompiled

set_option autoImplicit false
noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace MasterPackage.IndependentExponentialGapScalars

open LanglandsAssembly AHVRPNTSharpCutoff
open IndependentMovingWidthScalars IndependentMovingWidthArithmetic
open IndependentRetainedDamping

/-!
SOURCE PREPARED / UNCOMPILED. No new axiom.
For A<=X<=2A and log A>=16 the horizontal displacement is small enough
that width X * log A >= sqrt(log A)-1. With the retained damping estimate
the admissible gap scale becomes sqrt(A)*exp(sqrt(log A))/(1+log A).
The min with A merely handles small cutoffs and simplifies window counting.
-/

def rawExpGap (A : ℕ) : ℝ :=
  Real.sqrt (A:ℝ)*Real.exp (logRoot A)/(1+logRoot A^2)

def expGapScale (A : ℕ) : ℝ := min (A:ℝ) (rawExpGap A)

def gapComparison : ℝ := 2*Real.exp 1

theorem gapComparison_ge_two : 2≤gapComparison := by
  have h := Real.exp_le_exp.mpr (show (0:ℝ)≤1 by norm_num)
  rw [Real.exp_zero] at h
  unfold gapComparison
  linarith

theorem rawExpGap_nonneg (A : ℕ) : 0≤rawExpGap A := by
  unfold rawExpGap
  positivity

theorem expGapScale_nonneg (A : ℕ) : 0≤expGapScale A :=
  le_min (Nat.cast_nonneg A) (rawExpGap_nonneg A)

theorem expGapScale_le_self (A : ℕ) : expGapScale A≤(A:ℝ) := min_le_left _ _

theorem expGapScale_pos (A : ℕ) (hA : 1≤A) : 0<expGapScale A := by
  have ha : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  apply lt_min ha
  unfold rawExpGap
  positivity

/-- At late cutoffs the cap by A is inactive. -/
theorem expGapScale_eq_raw (A : ℕ) (hA : 1≤A)
    (hLog : 4≤Real.log (A:ℝ)) : expGapScale A=rawExpGap A := by
  have ha : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  have hu : 2≤logRoot A := by
    have hh := Real.sqrt_le_sqrt hLog
    norm_num at hh
    exact hh
  have hu2 := logRoot_sq (by linarith : 1≤Real.log (A:ℝ))
  have hsq : logRoot A≤Real.log (A:ℝ)/2 := by
    have hh := mul_le_mul_of_nonneg_right hu (show 0≤logRoot A by linarith)
    nlinarith only [hh,hu2]
  have hExp : Real.exp (logRoot A)≤Real.sqrt (A:ℝ) := by
    have hh := Real.exp_le_exp.mpr hsq
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos ha]
    rw [show Real.log (A:ℝ)*(1/2:ℝ)=Real.log (A:ℝ)/2 by ring]
    exact hh
  have hnum := mul_le_mul_of_nonneg_left hExp (Real.sqrt_nonneg (A:ℝ))
  rw [Real.mul_self_sqrt ha.le] at hnum
  unfold expGapScale
  apply min_eq_right
  unfold rawExpGap
  apply (div_le_iff₀ (by positivity : 0<1+logRoot A^2)).mpr
  have hn := mul_nonneg ha.le (sq_nonneg (logRoot A))
  nlinarith only [hnum,hn]

theorem LOG_ROOT_DIFFERENCE_LE_ONE (A X : ℕ)
    (hA : 1≤A) (hl : 1≤Real.log (A:ℝ)) (hAX : A≤X) (hXA : X≤2*A) :
    logRoot X≤logRoot A+1 := by
  have ha : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  have hx : 0<(X:ℝ) := ha.trans_le (by exact_mod_cast hAX)
  have hlog := Real.log_le_log ha (by exact_mod_cast hAX : (A:ℝ)≤X)
  have hu := logRoot_ge_one hl
  have hA2 := logRoot_sq hl
  have hX2 := logRoot_sq (hl.trans hlog)
  have hdiff : Real.log (X:ℝ)≤Real.log (A:ℝ)+1 := by
    calc
      _≤Real.log (2*(A:ℝ)) := Real.log_le_log hx (by exact_mod_cast hXA)
      _=Real.log 2+Real.log (A:ℝ) := Real.log_mul (by norm_num) ha.ne'
      _≤_ := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  by_contra! hbad
  have hh := mul_self_lt_mul_self (show 0≤logRoot A+1 by linarith) hbad
  nlinarith only [hh,hA2,hX2,hdiff,hu]

theorem expGapScale_comparable (A X : ℕ) (hA : 1≤A)
    (hl : 1≤Real.log (A:ℝ)) (hAX : A≤X) (hXA : X≤2*A) :
    expGapScale X≤gapComparison*expGapScale A := by
  have ha : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  have hx : 0≤(X:ℝ) := by positivity
  have hu := logRoot_ge_one hl
  have hv := (LOG_ROOT_COMPARISON A X hA hl hAX hXA).1
  have hd := LOG_ROOT_DIFFERENCE_LE_ONE A X hA hl hAX hXA
  have hExp : Real.exp (logRoot X)≤Real.exp (logRoot A)*Real.exp 1 := by
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr hd
  have hcast : (X:ℝ)≤4*(A:ℝ) := by
    have hh : (X:ℝ)≤2*(A:ℝ) := by exact_mod_cast hXA
    linarith
  have hs := Real.sqrt_le_sqrt hcast
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num] at hs
  have hden : 1+logRoot A^2≤1+logRoot X^2 := by
    have hh := mul_le_mul hv hv (show 0≤logRoot A by linarith) (Real.sqrt_nonneg _)
    nlinarith only [hh]
  have hnum := mul_le_mul hs hExp (Real.exp_pos _).le (by positivity)
  have hraw : rawExpGap X≤gapComparison*rawExpGap A := by
    unfold rawExpGap
    calc
      _≤((2*Real.sqrt (A:ℝ))*(Real.exp (logRoot A)*Real.exp 1))/
          (1+logRoot X^2) := div_le_div_of_nonneg_right hnum (by positivity)
      _≤((2*Real.sqrt (A:ℝ))*(Real.exp (logRoot A)*Real.exp 1))/
          (1+logRoot A^2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      _=_ := by unfold gapComparison; ring
  have hC : 0≤gapComparison := by linarith [gapComparison_ge_two]
  by_cases h : (A:ℝ)≤rawExpGap A
  · rw [show expGapScale A = (A:ℝ) from min_eq_left h]
    have hX : (X:ℝ)≤2*(A:ℝ) := by exact_mod_cast hXA
    exact (expGapScale_le_self X).trans
      (hX.trans (mul_le_mul_of_nonneg_right gapComparison_ge_two ha.le))
  · rw [show expGapScale A = rawExpGap A from min_eq_right (le_of_not_ge h)]
    exact (min_le_right (X:ℝ) (rawExpGap X)).trans hraw

theorem eventually_log_ge_sixteen :
    ∃ R : ℕ, ∀ A : ℕ, R≤A → 16≤Real.log (A:ℝ) := by
  have h : Tendsto (fun A : ℕ => Real.log (A:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact eventually_atTop.1 ((tendsto_atTop.1 h) 16)

/-- Keep the nearly full exponential endpoint damping. -/
theorem WIDTH_DAMPING_ON_DOUBLING_BLOCK
    (A X : ℕ) (hA : 1≤A) (hl : 1≤Real.log (A:ℝ)) (hAX : A≤X) (hXA : X≤2*A) :
    Real.exp (-width X*Real.log (A:ℝ))≤Real.exp 1*Real.exp (-logRoot A) := by
  let u := logRoot A
  have hu1 : 1≤u := logRoot_ge_one hl
  have hu : 0<u := by linarith
  have hu2 : u^2=Real.log (A:ℝ) := logRoot_sq hl
  have hdiff := LOG_ROOT_DIFFERENCE_LE_ONE A X hA hl hAX hXA
  have hcmp := (LOG_ROOT_COMPARISON A X hA hl hAX hXA).1
  have hv : 0<logRoot X := hu.trans_le hcmp
  have hvle : logRoot X≤u+1 := hdiff
  have hmul := mul_le_mul_of_nonneg_left hvle (show 0≤u-1 by linarith)
  have hb : u-1≤width X*Real.log (A:ℝ) := by
    rw [←hu2]
    change u-1≤(logRoot X)⁻¹*u^2
    rw [←div_eq_inv_mul]
    apply (le_div_iff₀ hv).mpr
    nlinarith only [hmul]
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by dsimp [u] at hb; linarith)

theorem MOVING_CORRECTED_SUM_EXP_GAP_BOUND
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (A X : ℕ) (η t : ℝ) (hA : 1≤A) (hl : 16≤Real.log (A:ℝ))
    (hAX : A≤X) (hXA : X≤2*A) (hη : 0≤η)
    (hg : (X:ℝ)-(A:ℝ)≤η*expGapScale A) :
    ‖correctedPrimeSum χ X (responsePoint X t)-
      correctedPrimeSum χ A (responsePoint A t)‖≤4*Real.exp 1*η := by
  let u := logRoot A
  let s := Real.sqrt (A:ℝ)
  let b := width X
  let c := width A
  let K := η*Real.exp u/(1+u^2)
  have hl1 : 1≤Real.log (A:ℝ) := by linarith
  have hu4 : 4≤u := by
    have hh := Real.sqrt_le_sqrt hl
    norm_num at hh
    exact hh
  have hu : 0<u := by linarith
  have hu1 : 1≤u := by linarith
  have hu2 : u^2=Real.log (A:ℝ) := logRoot_sq hl1
  have ha : 0<(A:ℝ) := by exact_mod_cast (show 0<A by omega)
  have hx : 0<(X:ℝ) := ha.trans_le (by exact_mod_cast hAX)
  have hs : 0<s := Real.sqrt_pos.2 ha
  have hK : 0≤K := by dsimp [K]; positivity
  have hg' : (X:ℝ)-(A:ℝ)≤K*s := by
    calc
      _≤η*expGapScale A := hg
      _≤η*rawExpGap A := mul_le_mul_of_nonneg_left (min_le_right _ _) hη
      _=_ := by unfold rawExpGap; dsimp [K,s,u]; ring
  obtain ⟨hb,hbc,_,hwidth⟩ := MOVING_WIDTH_FRAME A X K hA hl1 hAX hXA hK hg'
  change 0<b at hb
  change b≤c at hbc
  change c-b≤K/(2*s*u^3) at hwidth
  have hc : c≤1/4 := by
    change u⁻¹≤1/4
    rw [←one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hu4
  have hE : Real.exp (-b*Real.log (A:ℝ))≤Real.exp 1*Real.exp (-u) :=
    WIDTH_DAMPING_ON_DOUBLING_BLOCK A X hA hl1 hAX hXA
  let D := Real.exp (-b*Real.log (A:ℝ))
  have hD : 0<D := Real.exp_pos _
  have hlogX : Real.log (X:ℝ)≤2*u^2 := by
    rw [hu2]
    calc
      _≤Real.log (2*(A:ℝ)) := Real.log_le_log hx (by exact_mod_cast hXA)
      _=Real.log 2+Real.log (A:ℝ) := Real.log_mul (by norm_num) ha.ne'
      _≤_ := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hCut := CORRECTED_SUM_CUTOFF_DRIFT χ A X hA hAX b t hb.le
  have hCut' :
      ‖correctedPrimeSum χ X (point b t)-correctedPrimeSum χ A (point b t)‖≤
        2*K*(1+u^2)*D := by
    change ‖correctedPrimeSum χ X (point b t)-correctedPrimeSum χ A (point b t)‖≤
      ((X:ℝ)-(A:ℝ))*((Real.log (X:ℝ)+1)*D/s) at hCut
    have hlog0 := Real.log_nonneg (show (1:ℝ)≤X by exact_mod_cast (hA.trans hAX))
    calc
      _≤_ := hCut
      _≤K*s*((Real.log (X:ℝ)+1)*D/s) :=
        mul_le_mul_of_nonneg_right hg' (by positivity)
      _=K*(Real.log (X:ℝ)+1)*D := by field_simp [hs.ne'] <;> ring
      _≤_ := by
        have h := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (show Real.log (X:ℝ)+1≤2*(1+u^2) by linarith) hK) hD.le
        nlinarith only [h]
  have hHor := CORRECTED_DRIFT_RETAINED_DAMPING χ A hA b c t (hbc.trans hc) hbc
  have hHor' : ‖correctedPrimeSum χ A (point b t)-correctedPrimeSum χ A (point c t)‖≤
      2*K*(1+u^2)*D := by
    change ‖correctedPrimeSum χ A (point b t)-correctedPrimeSum χ A (point c t)‖≤
      4*(c-b)*((Real.log (A:ℝ))^2+Real.log (A:ℝ))*s*D at hHor
    rw [←hu2] at hHor
    calc
      _≤_ := hHor
      _≤4*(K/(2*s*u^3))*((u^2)^2+u^2)*s*D := by
        have h := mul_le_mul_of_nonneg_right hwidth
          (show 0≤4*((u^2)^2+u^2)*s*D by positivity)
        nlinarith only [h]
      _=2*K*(1+u^2)*D/u := by field_simp [hs.ne',hu.ne'] <;> ring
      _≤_ := (div_le_iff₀ hu).mpr (by
        have h := mul_le_mul_of_nonneg_left hu1 (show 0≤2*K*(1+u^2)*D by positivity)
        nlinarith only [h])
  have hTot : ‖correctedPrimeSum χ X (responsePoint X t)-
      correctedPrimeSum χ A (responsePoint A t)‖≤4*K*(1+u^2)*D := by
    change ‖correctedPrimeSum χ X (point b t)-correctedPrimeSum χ A (point c t)‖≤_
    rw [show correctedPrimeSum χ X (point b t)-correctedPrimeSum χ A (point c t)=
      (correctedPrimeSum χ X (point b t)-correctedPrimeSum χ A (point b t))+
      (correctedPrimeSum χ A (point b t)-correctedPrimeSum χ A (point c t)) by ring]
    exact (norm_add_le _ _).trans (by linarith only [hCut',hHor'])
  change D≤Real.exp 1*Real.exp (-u) at hE
  calc
    _≤_ := hTot
    _≤4*K*(1+u^2)*(Real.exp 1*Real.exp (-u)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _=4*Real.exp 1*η := by
      dsimp [K]
      have he : Real.exp u*Real.exp (-u)=1 := by rw [←Real.exp_add]; simp
      calc
        _=4*Real.exp 1*η*(Real.exp u*Real.exp (-u)) := by
          field_simp [show 1+u^2≠0 by positivity] <;> ring
        _=_ := by rw [he,mul_one]

#print axioms expGapScale_eq_raw
#print axioms expGapScale_comparable
#print axioms WIDTH_DAMPING_ON_DOUBLING_BLOCK
#print axioms MOVING_CORRECTED_SUM_EXP_GAP_BOUND

end MasterPackage.IndependentExponentialGapScalars
