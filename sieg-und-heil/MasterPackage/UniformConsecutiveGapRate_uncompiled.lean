import MasterPackage.FinitePairTripleGapTransfer_uncompiled
import MasterPackage.UniformComplexityWindows_uncompiled
import MasterPackage.MovingAffineGapMaster_uncompiled

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.UniformConsecutiveGapRate

open ChallengerDefinitions ArithmeticSpecialisations
open AffinePrimePowerNativeBoundV32 AffinePrimePowerStrippingV31
open AffineFiniteWindowError_uncompiled UniformComplexityWindows
open UniformSingularSeriesFloor FinitePairTripleGapTransfer
open LiteralPairGramV35 ExactPrimeWordEdges MixedPatternAsymptotic
open AffineMixedCountAsymptotics LogWeightRemoval MovingAffineGapMaster

attribute [local instance] Classical.propDecidable

/-!
SOURCE ONLY — UNCOMPILED.
A genuinely uniform order-three raw correlation rate is enough for
moving consecutive-gap asymptotics. No rate on the full master error
or on already deweighted counts is assumed. The explicit receiver
combines native prime-power stripping, the relative triple/pair
singular-series ceiling, a finite union bound, and logarithmic
weight comparison. The sufficient range D^2/log X -> 0 is not
claimed optimal. In particular every log^beta range, beta<1/2,
is covered by the final conditional theorem.
-/

def relativeConsecutiveCount (d X : ℕ) : ℝ :=
  consecutiveGapPrefix d X / (pairSystem d).singularSeries

theorem pairSystem_complexity (d X : ℕ) (hd : 0 < d)
    (hBound : (2*(d : ℝ)+4) ≤ (X : ℝ)^(1/4 : ℝ)) :
    BoundedComplexityAt 3 (pairSystem d) X := by
  refine ⟨by rw [pairSystem_card d hd]; decide, ?_⟩
  have he : affineEnvelopeCoefficient (pairSystem d) = d+3 := by
    change 1 + ∑ L ∈ (pairPattern d).toAffineSystem.forms,
      (L.slope+L.intercept) = d+3
    rw [pair_forms]
    have hn : (⟨1,0⟩ : AffineForm) ≠ ⟨1,d⟩ := by
      intro h
      have hh := congrArg AffineForm.intercept h
      omega
    rw [Finset.sum_insert hn,Finset.sum_singleton]
    simp
    omega
  rw [he]
  have h : ((d+3 : ℕ) : ℝ) ≤ 2*(d : ℝ)+4 := by push_cast; linarith
  exact h.trans hBound

theorem tripleSystem_complexity (d j X : ℕ) (hj : 0 < j) (hjd : j < d)
    (hBound : (2*(d : ℝ)+4) ≤ (X : ℝ)^(1/4 : ℝ)) :
    BoundedComplexityAt 3 (tripleSystem d j) X := by
  refine ⟨by rw [tripleSystem_card d j hj hjd], ?_⟩
  have he : affineEnvelopeCoefficient (tripleSystem d j) = d+j+4 := by
    change 1 + ∑ L ∈ insert (shiftForm j) (pairSystem d).forms,
      (L.slope+L.intercept) = d+j+4
    rw [Finset.sum_insert (intermediateForm_not_mem d j hj hjd)]
    change 1 + (1+j) + (∑ L ∈ (pairPattern d).toAffineSystem.forms,
      (L.slope+L.intercept)) = d+j+4
    rw [pair_forms]
    have hn : (⟨1,0⟩ : AffineForm) ≠ ⟨1,d⟩ := by
      intro h
      have hh := congrArg AffineForm.intercept h
      omega
    rw [Finset.sum_insert hn,Finset.sum_singleton]
    simp
    omega
  rw [he]
  have hjr : (j : ℝ) ≤ d := by exact_mod_cast hjd.le
  have h : ((d+j+4 : ℕ) : ℝ) ≤ 2*(d : ℝ)+4 := by push_cast; linarith
  exact h.trans hBound

/-- Finite normalized receiver with a common relative raw error e.
The head-count cost is charged only once, and the total intermediate
prime cost is d(d+e)/(a^3 log X). -/
theorem RELATIVE_GAP_SANDWICH_OF_PAIR_TRIPLE_BOUNDS
    (d X : ℕ) (hd : 0 < d) (he : 2 ∣ d) (hX : 2 ≤ X)
    (a e : ℝ) (ha : 0 < a) (ha1 : a < 1) (he0 : 0 ≤ e)
    (hA : 3 ≤ ⌊(X : ℝ)^a⌋₊) (hdX : d ≤ X)
    (hLog2 : Real.log 2 ≤ (1-a)*Real.log (X : ℝ))
    (hPair : |affinePrimePatternMass (pairSystem d) 1 X -
      (pairSystem d).singularSeries*(X : ℝ)| ≤
        e*((pairSystem d).singularSeries*(X : ℝ)))
    (hTriples : ∀ j : ℕ, 0 < j → j < d → (tripleSystem d j).Eligible →
      (tripleSystem d j).weightedCorrelation X ≤
        ((d : ℝ)+e)*((pairSystem d).singularSeries*(X : ℝ))) :
    (1-e)/(2-a)^2 - earlyBudget a 2 X/singularFloor 2 -
      (d : ℝ)*((d : ℝ)+e)/(a^3*Real.log (X : ℝ)) ≤
      relativeConsecutiveCount d X ∧
    relativeConsecutiveCount d X ≤ (1+e)/a^2 + earlyBudget a 2 X/singularFloor 2 := by
  let σ := (pairSystem d).singularSeries
  let x : ℝ := X
  let L : ℝ := Real.log x
  let A : ℕ := ⌊x^a⌋₊
  let c := singularFloor 2
  have hσ : 0 < σ := (AffineSingularSeriesConvergenceV34.ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE _ (pair_eligible_even d he)).2
  have hc : 0 < c := SINGULAR_FLOOR_POS 2
  have hcσ : c ≤ σ := UNIFORM_SINGULAR_SERIES_FLOOR 2 _
    (pair_eligible_even d he) (by rw [pairSystem_card d hd])
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < X by omega)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1 ≤ X by omega)
  have hL : 0 < L := Real.log_pos (by dsimp [x]; exact_mod_cast (show 1 < X by omega))
  have hAX : A ≤ X := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le hx1 ha1.le).trans_eq (Real.rpow_one x))
  have hA3 : 3 ≤ A := hA
  have hLate : ∀ n ∈ Finset.Icc (A+1) X, a*L ≤ Real.log (n : ℝ) := by
    intro n hn
    have hAn : A < n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hnr : x^a < (n : ℝ) := (Nat.floor_lt' (by omega : n ≠ 0)).mp hAn
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hx a) hnr.le
    rw [Real.log_rpow hx a] at hh
    exact hh
  have hUpper : ∀ n ∈ Finset.Icc 1 X, pairPrimeAt d n →
      Real.log (n : ℝ)*Real.log (n+d : ℕ) ≤ ((2-a)*L)^2 := by
    intro n hn hp
    have hnX := (Finset.mem_Icc.mp hn).2
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hp.1.pos
    have hp0 : 0 < ((n+d : ℕ) : ℝ) := by exact_mod_cast hp.2.pos
    have hn2 : (n : ℝ) ≤ 2*x := by
      dsimp [x]
      exact_mod_cast (show n ≤ 2*X by omega)
    have hnd2 : ((n+d : ℕ) : ℝ) ≤ 2*x := by
      dsimp [x]
      exact_mod_cast (show n+d ≤ 2*X by omega)
    have h1 := Real.log_le_log hn0 hn2
    have h2 := Real.log_le_log hp0 hnd2
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne'] at h1 h2
    have h1' : Real.log (n : ℝ) ≤ (2-a)*L := by
      change Real.log 2 ≤ (1-a)*L at hLog2
      linarith
    have h2' : Real.log (n+d : ℕ) ≤ (2-a)*L := by
      linarith
    rw [pow_two]
    exact mul_le_mul h1' h2' hp.2.log_pos.le (by positivity)
  have hS := FINITE_CONSECUTIVE_GAP_COUNT_SANDWICH d A X hd hA3 hAX
    (a*L) ((2-a)*L) (((d : ℝ)+e)*(σ*x))
    (by positivity) (by positivity) (by positivity) hLate hUpper hTriples
  have hPlo : (1-e)*(σ*x) ≤ affinePrimePatternMass (pairSystem d) 1 X := by
    have h := (abs_le.mp hPair).1
    change -(e*(σ*x)) ≤ affinePrimePatternMass (pairSystem d) 1 X-σ*x at h
    linarith
  have hPhi : affinePrimePatternMass (pairSystem d) 1 X ≤ (1+e)*(σ*x) := by
    have h := (abs_le.mp hPair).2
    change affinePrimePatternMass (pairSystem d) 1 X-σ*x ≤ e*(σ*x) at h
    linarith
  let f := L^2/(σ*x)
  have hf : 0 ≤ f := by dsimp [f]; positivity
  have hfEq : (consecutiveGapCount d X : ℝ)*f = relativeConsecutiveCount d X := by
    dsimp [f,relativeConsecutiveCount,consecutiveGapPrefix,L,x,σ]
    ring
  have hLo := mul_le_mul_of_nonneg_right
    ((sub_le_sub_right (sub_le_sub_right
      (div_le_div_of_nonneg_right hPlo (sq_nonneg ((2-a)*L))) (A : ℝ)) _).trans hS.1) hf
  have hHi := mul_le_mul_of_nonneg_right
    (hS.2.trans (add_le_add_left
      (div_le_div_of_nonneg_right hPhi (sq_nonneg (a*L))) (A : ℝ))) hf
  rw [hfEq] at hLo hHi
  have hLoeq :
      (((1-e)*(σ*x))/((2-a)*L)^2 - (A : ℝ) -
        (d : ℝ)*((((d : ℝ)+e)*(σ*x))/(a*L)^3))*f =
      (1-e)/(2-a)^2 - (A : ℝ)*f -
        (d : ℝ)*((d : ℝ)+e)/(a^3*L) := by
    dsimp [f]
    field_simp [hx.ne',hσ.ne',hL.ne',ha.ne',
      show (2-a) ≠ 0 by linarith] <;> ring
  have hHieq :
      ((A : ℝ)+((1+e)*(σ*x))/(a*L)^2)*f =
      (1+e)/a^2+(A : ℝ)*f := by
    dsimp [f]
    field_simp [hx.ne',hσ.ne',hL.ne',ha.ne'] <;> ring
  rw [hLoeq] at hLo
  rw [hHieq] at hHi
  have hAf : (A : ℝ)*f ≤ earlyBudget a 2 X/c := by
    calc
      _ ≤ x^a*f :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hx.le _)) hf
      _ = earlyBudget a 2 X/σ := by
        dsimp [f,earlyBudget,L,x]
        ring
      _ ≤ _ := by
        have hE : 0 ≤ earlyBudget a 2 X := by unfold earlyBudget; positivity
        exact div_le_div_of_nonneg_left hE hc hcσ
  exact ⟨by linarith, by linarith⟩

def rawRateError (C θ : ℝ) (X : ℕ) : ℝ :=
  C*(X : ℝ)^(θ-1)

theorem rawRateError_zero (C θ : ℝ) (hθ : θ < 1) :
    Tendsto (rawRateError C θ) atTop (𝓝 0) := by
  have hPow : Tendsto (fun X : ℕ => (X : ℝ)^(θ-1)) atTop (𝓝 0) := by
    have h := (Real.tendsto_rpow_neg_atTop (y := 1-θ) (by linarith)).comp
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop)
    simpa only [show -(1-θ) = θ-1 by ring] using h
  simpa [rawRateError] using (tendsto_const_nhds.mul hPow :
    Tendsto (fun X : ℕ => C*(X : ℝ)^(θ-1)) atTop (𝓝 (C*0)))

/-- Transfer a uniform power-saving RAW correlation rate on systems of
order at most three. The relative count error need not itself have a
power-saving rate; the actual logarithmic losses remain visible. -/
theorem UNIFORM_RAW_RATE_TO_GAP_SANDWICH
    (θ : ℝ) (hθ : (3/4 : ℝ) ≤ θ)
    (hRate : UniformComplexityPrefixRate 3 θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → a < 1 →
      ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d → 2 ∣ d → d ≤ X →
        2*(d : ℝ)+4 ≤ (X : ℝ)^(1/4 : ℝ) →
        (1-rawRateError C θ X)/(2-a)^2 -
          earlyBudget a 2 X/singularFloor 2 -
          (d : ℝ)*((d : ℝ)+rawRateError C θ X)/
            (a^3*Real.log (X : ℝ)) ≤ relativeConsecutiveCount d X ∧
        relativeConsecutiveCount d X ≤
          (1+rawRateError C θ X)/a^2 + earlyBudget a 2 X/singularFloor 2 := by
  obtain ⟨E,hE,N,hN⟩ := hRate
  obtain ⟨D,hD,J,hJ⟩ := UNIFORM_MOVING_CONTAMINATION_POWER_BOUND 3
  let c := singularFloor 2
  have hc : 0 < c := SINGULAR_FLOOR_POS 2
  let C := (E+D)/c
  have hC : 0 ≤ C := div_nonneg (add_nonneg hE hD) hc.le
  refine ⟨C,hC,?_⟩
  intro a ha ha1
  have hNat : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun X : ℕ => (X : ℝ)^a) atTop atTop :=
    (Real.tendsto_rpow_atTop ha).comp hNat
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hδ : 0 < 1-a := by linarith
  filter_upwards [eventually_ge_atTop (max 2 (max N J)),
    (tendsto_atTop.1 hPow) 3,
    (tendsto_atTop.1 hLog) (Real.log 2/(1-a))] with X hX hHead hLogX
  intro d hd he hdX hComp
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hNX : N ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hJX : J ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hx : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  let S := pairSystem d
  let σ := S.singularSeries
  let e := rawRateError C θ X
  have hS : S.Eligible := pair_eligible_even d he
  have hσ : 0 < σ := (AffineSingularSeriesConvergenceV34.ELIGIBLE_SINGULAR_SERIES_CONVERGES_AND_POSITIVE S hS).2
  have hcσ : c ≤ σ := UNIFORM_SINGULAR_SERIES_FLOOR 2 S hS
    (by change (pairSystem d).forms.card ≤ 2; rw [pairSystem_card d hd])
  have hSComp : BoundedComplexityAt 3 S X := pairSystem_complexity d X hd hComp
  have hRaw := hN X hNX S hS hSComp
  have hCont := hJ X hJX S hS.2.1 hSComp
  have hCont' : affinePrimePowerContamination S 1 X ≤ D*(X : ℝ)^θ :=
    hCont.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 hθ) hD)
  have hEscale : (E+D)*(X : ℝ)^θ ≤ e*(σ*(X : ℝ)) := by
    have hPowEq : (X : ℝ)^(θ-1)*(X : ℝ) = (X : ℝ)^θ := by
      calc
        _ = (X : ℝ)^(θ-1)*(X : ℝ)^(1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring
    have hCscale : E+D = C*c := by
      dsimp [C]
      field_simp [hc.ne']
    calc
      _ = C*c*(X : ℝ)^θ := by rw [← hCscale]
      _ ≤ C*σ*(X : ℝ)^θ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcσ hC) (Real.rpow_nonneg hx.le _)
      _ = _ := by
        dsimp [e,rawRateError]
        rw [show C*(X : ℝ)^(θ-1)*(σ*(X : ℝ)) =
          C*σ*((X : ℝ)^(θ-1)*(X : ℝ)) by ring,hPowEq]
  have hPair : |affinePrimePatternMass S 1 X-σ*(X : ℝ)| ≤ e*(σ*(X : ℝ)) := by
    have hsplit := affineTailWeightedMass_decomposition S 1 X
    change S.weightedCorrelation X = affinePrimePatternMass S 1 X+
      affinePrimePowerContamination S 1 X at hsplit
    have hnon := affinePrimePowerContamination_nonneg S 1 X
    unfold affinePrefixError at hRaw
    apply (abs_le.mpr _)
    constructor <;> linarith [(abs_le.mp hRaw).1,(abs_le.mp hRaw).2]
  have hTriple : ∀ j : ℕ, 0 < j → j < d → (tripleSystem d j).Eligible →
      (tripleSystem d j).weightedCorrelation X ≤ ((d : ℝ)+e)*(σ*(X : ℝ)) := by
    intro j hj hjd hT
    have hTComp := tripleSystem_complexity d j X hj hjd hComp
    have ht := hN X hNX (tripleSystem d j) hT hTComp
    have hRatio := TRIPLE_SINGULAR_SERIES_RELATIVE_BOUND d j he hj hjd hT
    unfold affinePrefixError at ht
    have hσX := mul_le_mul_of_nonneg_right hRatio hx.le
    have hE' : E*(X : ℝ)^θ ≤ (E+D)*(X : ℝ)^θ :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hx.le _)
    nlinarith only [(abs_le.mp ht).2,hσX,hE',hEscale]
  have hA : 3 ≤ ⌊(X : ℝ)^a⌋₊ :=
    (Nat.le_floor_iff' (by decide : (3 : ℕ) ≠ 0)).mpr (by exact hHead)
  have hlog2 : Real.log 2 ≤ (1-a)*Real.log (X : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hLogX
  exact RELATIVE_GAP_SANDWICH_OF_PAIR_TRIPLE_BOUNDS d X hd he hX2 a e
    ha ha1 (by dsimp [e,rawRateError]; positivity) hA hdX hlog2 hPair hTriple

def UniformGapCountLaw (B : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    ∀ d : ℕ, 0 < d → 2 ∣ d → d ≤ B X →
      |relativeConsecutiveCount d X-1| < ε

/-- Generic moving range: a numerical range satisfying the finite-complexity
budget and B(B+1)/log X -> 0 inherits uniform relative asymptotics. -/
theorem RAW_RATE_TO_UNIFORM_GAP_COUNT
    (θ : ℝ) (hθ : (3/4 : ℝ) ≤ θ) (hθ1 : θ < 1)
    (hRate : UniformComplexityPrefixRate 3 θ)
    (B : ℕ → ℕ)
    (hRange : ∀ᶠ X : ℕ in atTop, B X ≤ X ∧
      2*(B X : ℝ)+4 ≤ (X : ℝ)^(1/4 : ℝ))
    (hBudget : Tendsto (fun X : ℕ =>
      (B X : ℝ)*((B X : ℝ)+1)/Real.log (X : ℝ)) atTop (𝓝 0)) :
    UniformGapCountLaw B := by
  obtain ⟨C,hC,hS⟩ := UNIFORM_RAW_RATE_TO_GAP_SANDWICH θ hθ hRate
  have hE := rawRateError_zero C θ hθ1
  intro ε hε
  have hcontL : ContinuousAt (fun a : ℝ => 1/(2-a)^2) 1 := by
    apply continuousAt_const.div
    · exact ((continuous_const.sub continuous_id).pow 2).continuousAt
    · norm_num
  have hcontU : ContinuousAt (fun a : ℝ => 1/a^2) 1 := by
    apply continuousAt_const.div
    · exact (continuous_id.pow 2).continuousAt
    · norm_num
  have hA : ∀ᶠ a : ℝ in 𝓝 1, 1-ε < 1/(2-a)^2 ∧ 1/a^2 < 1+ε := by
    have hl := hcontL.tendsto.eventually
      (gt_mem_nhds (show 1-ε < 1/(2-(1 : ℝ))^2 by norm_num <;> linarith))
    have hu := hcontU.tendsto.eventually
      (lt_mem_nhds (show 1/(1 : ℝ)^2 < 1+ε by norm_num <;> linarith))
    exact hl.and hu
  obtain ⟨a,ha,ha1,hLa,hUa⟩ := exists_unit_left_of_eventually _ hA
  have hc : singularFloor 2 ≠ 0 := (SINGULAR_FLOOR_POS 2).ne'
  have hHead : Tendsto (fun X : ℕ => earlyBudget a 2 X/singularFloor 2)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using (earlyBudget_tendsto_zero a ha1 2).div tendsto_const_nhds hc
  have hLoss : Tendsto (fun X : ℕ =>
      ((B X : ℝ)*((B X : ℝ)+1)/Real.log (X : ℝ))/a^3)
      atTop (𝓝 (0 : ℝ)) := by
    simpa using hBudget.div tendsto_const_nhds (pow_pos ha 3).ne'
  have hLower : Tendsto (fun X : ℕ =>
      (1-rawRateError C θ X)/(2-a)^2 -
        earlyBudget a 2 X/singularFloor 2 -
        ((B X : ℝ)*((B X : ℝ)+1)/Real.log (X : ℝ))/a^3)
      atTop (𝓝 (1/(2-a)^2)) := by
    have h := (((tendsto_const_nhds.sub hE).div tendsto_const_nhds
      (pow_pos (show 0 < 2-a by linarith) 2).ne').sub hHead).sub hLoss
    simpa using h
  have hUpper : Tendsto (fun X : ℕ =>
      (1+rawRateError C θ X)/a^2+earlyBudget a 2 X/singularFloor 2)
      atTop (𝓝 (1/a^2)) := by
    have h := ((tendsto_const_nhds.add hE).div tendsto_const_nhds
      (pow_pos ha 2).ne').add hHead
    simpa using h
  filter_upwards [hRange,hS a ha ha1,
    hLower.eventually (gt_mem_nhds hLa),hUpper.eventually (lt_mem_nhds hUa),
    hE.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (2 : ℕ)] with X hRX hSX hLX hUX heX hX
  intro d hd he hdB
  have hdX : d ≤ X := hdB.trans hRX.1
  have hdr : (d : ℝ) ≤ B X := by exact_mod_cast hdB
  have hComp : 2*(d : ℝ)+4 ≤ (X : ℝ)^(1/4 : ℝ) := by linarith [hRX.2]
  have hh := hSX d hd he hdX hComp
  have hlog : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hNum : (d : ℝ)*((d : ℝ)+rawRateError C θ X) ≤
      (B X : ℝ)*((B X : ℝ)+1) := by
    have hr : 0 ≤ rawRateError C θ X := by unfold rawRateError; positivity
    exact mul_le_mul hdr (by linarith) (by positivity) (by positivity)
  have hCost : (d : ℝ)*((d : ℝ)+rawRateError C θ X)/(a^3*Real.log (X : ℝ)) ≤
      ((B X : ℝ)*((B X : ℝ)+1)/Real.log (X : ℝ))/a^3 := by
    calc
      _ ≤ ((B X : ℝ)*((B X : ℝ)+1))/(a^3*Real.log (X : ℝ)) :=
        div_le_div_of_nonneg_right hNum (by positivity)
      _ = _ := by ring
  rw [abs_lt]
  constructor <;> linarith [hh.1,hh.2]

def logarithmicGapBudget (β : ℝ) (X : ℕ) : ℕ :=
  ⌊(Real.log (X : ℝ))^β⌋₊

/-- The subcritical log-power schedule obeys both numerical budgets.
All estimates here are elementary real analysis, not prime distribution. -/
theorem logarithmicGapBudget_conditions (β : ℝ) (hβ : 0 < β)
    (hβ1 : β < 1/2) :
    (∀ᶠ X : ℕ in atTop, logarithmicGapBudget β X ≤ X ∧
      2*(logarithmicGapBudget β X : ℝ)+4 ≤ (X : ℝ)^(1/4 : ℝ)) ∧
    Tendsto (fun X : ℕ =>
      (logarithmicGapBudget β X : ℝ)*((logarithmicGapBudget β X : ℝ)+1)/
        Real.log (X : ℝ)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hLog := Real.tendsto_log_atTop.comp hNat
  have hPow : Tendsto (fun X : ℕ => (X : ℝ)^(1/4 : ℝ)) atTop atTop :=
    (Real.tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/4)).comp hNat
  have hSmall : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x ^ β‖ ≤ (1/4 : ℝ)*‖x^(1/4 : ℝ)‖ :=
    (Real.isLittleO_log_rpow_rpow_atTop (s := (1/4 : ℝ)) β
      (by norm_num)).bound (by norm_num)
  constructor
  · filter_upwards [hNat.eventually hSmall,(tendsto_atTop.1 hPow) 8,
      (tendsto_atTop.1 hLog) 1,eventually_ge_atTop (2 : ℕ)] with X hS hP hL hX
    have hx : 0 ≤ (X : ℝ) := by positivity
    have hx1 : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hb : (logarithmicGapBudget β X : ℝ) ≤ (Real.log (X : ℝ))^β :=
      Nat.floor_le (Real.rpow_nonneg (by linarith) _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
      (Real.rpow_nonneg (by linarith : 0 ≤ Real.log (X : ℝ)) _),
      abs_of_nonneg (Real.rpow_nonneg hx _)] at hS
    have hXX : (X : ℝ)^(1/4 : ℝ) ≤ X :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)).trans_eq (Real.rpow_one _)
    constructor
    · exact_mod_cast (show (logarithmicGapBudget β X : ℝ) ≤ (X : ℝ) from by linarith)
    · linarith
  · have hExp : 0 < 1-2*β := by linarith
    have hDecay : Tendsto (fun X : ℕ => 2*(Real.log (X : ℝ))^(2*β-1))
        atTop (𝓝 (0 : ℝ)) := by
      have h := (Real.tendsto_rpow_neg_atTop (y := 1-2*β) hExp).comp hLog
      have h' : Tendsto (fun X : ℕ => (Real.log (X : ℝ))^(2*β-1))
          atTop (𝓝 0) := by simpa only [show -(1-2*β) = 2*β-1 by ring] using h
      simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ))
        atTop (𝓝 2)).mul h')
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDecay
    · filter_upwards [(tendsto_atTop.1 hLog) 1] with X hL
      exact div_nonneg (by positivity) (by linarith)
    · filter_upwards [(tendsto_atTop.1 hLog) 1] with X hL
      let L := Real.log (X : ℝ)
      have hL1 : 1 ≤ L := hL
      have hLp : 0 < L := by linarith
      have hB : (logarithmicGapBudget β X : ℝ) ≤ L^β :=
        Nat.floor_le (Real.rpow_nonneg hLp.le _)
      have hP : 1 ≤ L^β := by
        calc
          1 = L^(0 : ℝ) := by simp
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 hβ.le
      have hB1 : (logarithmicGapBudget β X : ℝ)+1 ≤ 2*L^β := by linarith
      change (logarithmicGapBudget β X : ℝ)*((logarithmicGapBudget β X : ℝ)+1)/L
        ≤ 2*L^(2*β-1)
      calc
        _ ≤ (L^β*(2*L^β))/L := div_le_div_of_nonneg_right
          (mul_le_mul hB hB1 (by positivity) (Real.rpow_nonneg hLp.le _)) hLp.le
        _ = 2*((L^β*L^β)/L) := by ring
        _ = _ := by
          rw [← Real.rpow_add hLp, show β+β = 2*β by ring,
            ← Real.rpow_sub_one hLp.ne']

theorem LOG_POWER_RANGE_CONSECUTIVE_GAP_ASYMPTOTIC
    (θ : ℝ) (hθ : (3/4 : ℝ) ≤ θ) (hθ1 : θ < 1)
    (hRate : UniformComplexityPrefixRate 3 θ)
    (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1/2) :
    UniformGapCountLaw (logarithmicGapBudget β) := by
  obtain ⟨hRange,hBudget⟩ := logarithmicGapBudget_conditions β hβ hβ1
  exact RAW_RATE_TO_UNIFORM_GAP_COUNT θ hθ hθ1 hRate _ hRange hBudget

#print axioms RELATIVE_GAP_SANDWICH_OF_PAIR_TRIPLE_BOUNDS
#print axioms UNIFORM_RAW_RATE_TO_GAP_SANDWICH
#print axioms RAW_RATE_TO_UNIFORM_GAP_COUNT
#print axioms LOG_POWER_RANGE_CONSECUTIVE_GAP_ASYMPTOTIC

end MasterPackage.UniformConsecutiveGapRate
