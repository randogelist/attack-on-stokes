import AttackOnCollatz.WindowMassNormalization

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnCollatz

/-- The previously stated uniform Selberg hypothesis implies the strictly
more focused one-scale input. No theta-error hypothesis is used. -/
theorem fixedWindowVarianceRate_of_selberg
    (hV : ShortIntervalMeanSquare) : FixedWindowVarianceRate := by
  obtain ⟨Cv,hCv,hVar⟩ := hV
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp eventual_log_frame
  refine ⟨Real.sqrt (20*Cv),Real.sqrt_pos.mpr (by positivity),max 16 N,
    le_max_left _ _,?_⟩
  intro X hX
  obtain ⟨hX2,hL,hLL,h8⟩ := hN X ((le_max_right 16 N).trans hX)
  let x : ℝ := X
  let L : ℝ := Real.log x
  let H := windowLength X
  let h : ℝ := H
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<X by omega)
  have hx1 : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤X by omega)
  have hL' : 2≤L := hL
  have hLp : 0<L := by linarith
  have hHlo : L^4≤h := (windowLength_real_bounds X hL).1
  have hHp : 0<h := lt_of_lt_of_le (by positivity : 0<L^4) hHlo
  have hHpos : 0<H := by exact_mod_cast hHp
  have hHX : H<X := windowLength_lt_of_log_frame X hX2 hL h8
  have h2log : Real.log (2*x)≤2*L := by
    rw [Real.log_mul (by norm_num) hx.ne']
    have hlog2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    change Real.log 2+L≤2*L
    linarith
  have h2log0 : 0≤Real.log (2*x) := Real.log_nonneg (by linarith)
  have hlog2sq : (Real.log (2*x))^2≤4*L^2 := by
    calc
      _≤(2*L)^2 := by gcongr
      _=_ := by ring
  have hlog2four : (Real.log (2*x))^4≤16*L^4 := by
    calc
      _≤(2*L)^4 := by gcongr
      _=_ := by ring
  have hv1 : (Real.log (2*x))^2/h≤4/L^2 := by
    apply (div_le_div_iff₀ hHp (sq_pos_of_pos hLp)).mpr
    calc
      _≤(4*L^2)*L^2 := mul_le_mul_of_nonneg_right hlog2sq (sq_nonneg L)
      _=4*L^4 := by ring
      _≤_ := mul_le_mul_of_nonneg_left hHlo (by norm_num)
  have hv2 : (Real.log (2*x))^4/h^2≤16/L^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hHp) (sq_pos_of_pos hLp)).mpr
    have h6 : L^6≤L^8 := pow_le_pow_right₀ (by linarith : 1≤L) (by decide)
    have hH2 : L^8≤h^2 := by
      calc
        L^8=(L^4)^2 := by ring
        _≤_ := by gcongr
    calc
      _≤(16*L^4)*L^2 := mul_le_mul_of_nonneg_right hlog2four (sq_nonneg L)
      _=16*L^6 := by ring
      _≤16*L^8 := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _≤_ := mul_le_mul_of_nonneg_left hH2 (by norm_num)
  have hV0 := hVar X H hX2 hHpos hHX.le
  change mangoldtWindowVariance X H≤
    Cv*(x*h*(Real.log (2*x))^2+x*(Real.log (2*x))^4) at hV0
  have hVnorm : mangoldtWindowVariance X H/(x*h^2)≤20*Cv/L^2 := by
    calc
      _≤Cv*(x*h*(Real.log (2*x))^2+x*(Real.log (2*x))^4)/(x*h^2) :=
        div_le_div_of_nonneg_right hV0 (by positivity)
      _=Cv*((Real.log (2*x))^2/h+(Real.log (2*x))^4/h^2) := by
        field_simp [hx.ne',hHp.ne'] <;> ring
      _≤Cv*(4/L^2+16/L^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hv1 hv2) hCv.le
      _=_ := by ring
  change Real.sqrt (mangoldtWindowVariance X H/(x*h^2))≤Real.sqrt (20*Cv)*rate X
  calc
    _≤Real.sqrt (20*Cv/L^2) := Real.sqrt_le_sqrt hVnorm
    _=Real.sqrt (20*Cv)/L := by
      rw [Real.sqrt_div (by positivity : 0≤20*Cv),Real.sqrt_sq hLp.le]
    _=Real.sqrt (20*Cv)*(1/L) := by ring
    _≤_ := mul_le_mul_of_nonneg_left (inverse_log_le_rate X hL hLL)
      (Real.sqrt_nonneg _)

/-- Three-input receiver for the original uniform Selberg statement. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_selberg_three_inputs
    (hCoal : BalancedCoalescenceEstimate)
    (hSieve : PrimeResidueUpper)
    (hV : ShortIntervalMeanSquare) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_three_inputs hCoal hSieve
    (fixedWindowVarianceRate_of_selberg hV)

/-- Conditional RH wrapper. The remaining Selberg implication is explicit.
It is not supplied by the existing sharp AHVRPNT reconstruction axiom. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_frontier_reduced
    (hRH : RiemannHypothesis)
    (hCoal : BalancedCoalescenceEstimate)
    (hSieve : PrimeResidueUpper)
    (hSelberg : SelbergFromRH) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_selberg_three_inputs hCoal hSieve
    (hSelberg hRH)

end AttackOnCollatz
