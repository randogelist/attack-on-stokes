import AttackOnCollatz.ArithmeticClosure

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter Asymptotics

namespace AttackOnCollatz

/-!
Scalar absorption for the literal arithmetic budget. The only analytic
premises used below are the explicit theta error and Selberg variance.
The prime-power and prime-count/Abel estimates are imported from the
pinned Mathlib Chebyshev module, not postulated again.
-/

theorem starts_eq_Ioc (X : ℕ) : starts X = Finset.Ioc 0 X := by
  ext n
  simp only [starts, Finset.mem_Icc, Finset.mem_Ioc]
  omega

theorem primesUpTo_eq_primesLE (X : ℕ) : primesUpTo X = Nat.primesLE X := by
  rw [Nat.primesLE_eq_filter_Icc_one]
  rfl

theorem primesUpTo_card_eq_count (X : ℕ) :
    (primesUpTo X).card = Nat.primeCounting X := by
  rw [primesUpTo_eq_primesLE, Nat.primesLE_card_eq_primeCounting]

theorem local_theta_eq (X : ℕ) : chebyshevTheta X = Chebyshev.theta (X : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, chebyshevTheta, primesUpTo_eq_primesLE]

theorem local_psi_eq (X : ℕ) : chebyshevPsi X = Chebyshev.psi (X : ℝ) := by
  rw [Chebyshev.psi, Nat.floor_natCast, chebyshevPsi, starts_eq_Ioc]

theorem nonPrimeMangoldtMass_eq_psi_sub_theta (X : ℕ) :
    nonPrimeMangoldtMass X = Chebyshev.psi (X : ℝ) - Chebyshev.theta (X : ℝ) := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast,
    nonPrimeMangoldtMass, starts_eq_Ioc]

/-- The proper-prime-power error already has an unconditional library
square-root bound; no new analytic input is needed for it. -/
theorem native_nonPrimeMangoldtMass_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ,
      nonPrimeMangoldtMass X ≤ C * Real.sqrt (X : ℝ) := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨|c|+1, by positivity, ?_⟩
  intro X
  rw [nonPrimeMangoldtMass_eq_psi_sub_theta]
  exact (hc (X : ℝ)).trans
    (mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (Real.sqrt_nonneg _))

/-- Exact natural-cutoff transfer of the Abel-summation big-O result. -/
theorem native_primeLogDeficit_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → 2 ≤ X →
      primeLogDeficit X ≤ C * (X : ℝ) / Real.log (X : ℝ) := by
  obtain ⟨C,hC,hO⟩ := Asymptotics.isBigO_iff'.mp
    Chebyshev.primeCounting_sub_theta_div_log_isBigO
  have hc : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have he := hc.eventually hO
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
  refine ⟨C,hC,N,?_⟩
  intro X hNX hX
  let x : ℝ := X
  let L : ℝ := Real.log x
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0 < X by omega)
  have hL : 0 < L := by
    apply Real.log_pos
    dsimp [x]
    exact_mod_cast (show 1 < X by omega)
  have ho := hN X hNX
  change ‖((Nat.primeCounting ⌊(X : ℝ)⌋₊ : ℕ) : ℝ) -
      Chebyshev.theta (X : ℝ) / Real.log (X : ℝ)‖ ≤
      C * ‖(X : ℝ) / Real.log (X : ℝ)^2‖ at ho
  rw [Nat.floor_natCast, ← primesUpTo_card_eq_count, ← local_theta_eq,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hx.le (sq_nonneg L))] at ho
  change |((primesUpTo X).card : ℝ) - chebyshevTheta X/L| ≤ C*(x/L^2) at ho
  calc
    primeLogDeficit X =
        L * (((primesUpTo X).card : ℝ) - chebyshevTheta X/L) := by
      rw [primeLogDeficit_eq]
      change ((primesUpTo X).card : ℝ)*L - chebyshevTheta X = _
      field_simp [hL.ne'] <;> ring
    _ ≤ L*|((primesUpTo X).card : ℝ)-chebyshevTheta X/L| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hL.le
    _ ≤ L*(C*(x/L^2)) := mul_le_mul_of_nonneg_left ho hL.le
    _ = _ := by change _ = C*x/L; field_simp [hL.ne'] <;> ring

/-- All large cutoffs satisfy one common elementary growth frame. -/
theorem eventual_log_frame :
    ∀ᶠ X : ℕ in atTop, 2 ≤ X ∧
      2 ≤ Real.log (X : ℝ) ∧
      1 ≤ Real.log (Real.log (X : ℝ)) ∧
      (Real.log (X : ℝ))^8 ≤ Real.sqrt (X : ℝ) := by
  have hc : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hc
  have hll : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hl
  have hpow : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x ^ (8 : ℝ)‖ ≤ 1 * ‖x ^ (1/2 : ℝ)‖ :=
    (Real.isLittleO_log_rpow_rpow_atTop (s := (1/2 : ℝ)) 8 (by norm_num)).bound
      (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (2 : ℕ),
      hl.eventually (eventually_ge_atTop (2 : ℝ)),
      hll.eventually (eventually_ge_atTop (1 : ℝ)),
      hc.eventually hpow] with X hX hL hLL hp
  refine ⟨hX,hL,hLL,?_⟩
  change ‖Real.log (X : ℝ) ^ (8 : ℝ)‖ ≤
    1*‖(X : ℝ) ^ (1/2 : ℝ)‖ at hp
  rw [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (Real.log (X : ℝ))^8),
    abs_of_nonneg (Real.sqrt_nonneg _), one_mul] at hp
  exact hp

theorem inverse_log_le_rate (X : ℕ)
    (hL : 2 ≤ Real.log (X : ℝ)) (hLL : 1 ≤ Real.log (Real.log (X : ℝ))) :
    1 / Real.log (X : ℝ) ≤ rate X := by
  let L := Real.log (X : ℝ)
  have hLp : 0 < L := by dsimp [L]; linarith
  have hL' : 2 ≤ L := hL
  have hLL' : 1 ≤ Real.log L := hLL
  unfold rate
  change 1/L ≤ Real.sqrt (Real.log L/L)
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, one_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hLp) hLp).mpr
  have h1 : L ≤ L^2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_right hLL' (sq_nonneg L)
  nlinarith

theorem windowLength_real_bounds (X : ℕ) (hL : 2 ≤ Real.log (X : ℝ)) :
    (Real.log (X : ℝ))^4 ≤ (windowLength X : ℝ) ∧
      (windowLength X : ℝ) ≤ 2*(Real.log (X : ℝ))^4 := by
  let L := Real.log (X : ℝ)
  have hL' : 2 ≤ L := hL
  have h4 : 16 ≤ L^4 := by
    calc
      16 = (2 : ℝ)^4 := by norm_num
      _ ≤ L^4 := by gcongr
  have hlo := Nat.le_ceil (L^4)
  have hhi := Nat.ceil_lt_add_one (by positivity : 0 ≤ L^4)
  change L^4 ≤ ((⌈L^4⌉₊+1 : ℕ) : ℝ) ∧
    ((⌈L^4⌉₊+1 : ℕ) : ℝ) ≤ 2*L^4
  push_cast
  constructor <;> linarith

/-- Fully scalar arithmetic absorption, with all cutoff normalizations
preserved. Source candidate; native compiler validation is required. -/
theorem native_arithmeticBudgetAbsorption : ArithmeticBudgetAbsorption := by
  intro hV hTheta _hCount
  obtain ⟨Cv,hCv,hVar⟩ := hV
  obtain ⟨Ct,hCt,hTh⟩ := hTheta
  obtain ⟨Cd,hCd,Nd,hDelta⟩ := native_primeLogDeficit_bound
  obtain ⟨Ce,hCe,hE⟩ := native_nonPrimeMangoldtMass_bound
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp eventual_log_frame
  let A : ℝ := 4*Ct + 2*Cd + Ce + Real.sqrt (20*Cv) + 10
  refine ⟨A,by dsimp [A]; positivity,max 16 (max N Nd),le_max_left _ _,?_⟩
  intro X hX
  have hN' : N ≤ X := (le_max_left N Nd).trans ((le_max_right 16 (max N Nd)).trans hX)
  have hNd' : Nd ≤ X := (le_max_right N Nd).trans ((le_max_right 16 (max N Nd)).trans hX)
  obtain ⟨hX2,hL,hLL,h8⟩ := hN X hN'
  let x : ℝ := X
  let L : ℝ := Real.log x
  let s : ℝ := Real.sqrt x
  let H : ℕ := windowLength X
  let h : ℝ := H
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (show 0<X by omega)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (show 1≤X by omega)
  have hL2 : 2 ≤ L := hL
  have hLp : 0 < L := by linarith
  have hs : 0 < s := Real.sqrt_pos.2 hx
  have hss : s^2 = x := Real.sq_sqrt hx.le
  have hsx : s ≤ x := by
    have hs1 : 1 ≤ s := (Real.one_le_sqrt).mpr hx1
    nlinarith
  have hp : ∀ k : ℕ, k ≤ 8 → L^k ≤ s := by
    intro k hk
    have hp8 : L^8 ≤ s := h8
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ L) hk).trans hp8
  obtain ⟨hHlo,hHhi⟩ := windowLength_real_bounds X hL
  change L^4 ≤ h at hHlo
  change h ≤ 2*L^4 at hHhi
  have hHp : 0 < h := lt_of_lt_of_le (by positivity : 0<L^4) hHlo
  have hHpos : 0 < H := by exact_mod_cast hHp
  have h4 : 16 ≤ L^4 := by
    calc
      16 = (2 : ℝ)^4 := by norm_num
      _ ≤ L^4 := by gcongr
  have hHXr : h < x := by
    calc
      h ≤ 2*L^4 := hHhi
      _ < L^4*L^4 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = L^8 := by ring
      _ ≤ s := hp 8 le_rfl
      _ ≤ x := hsx
  have hHX : H < X := by exact_mod_cast hHXr
  refine ⟨hHX,?_⟩
  have h2log : Real.log (2*x) ≤ 2*L := by
    rw [Real.log_mul (by norm_num) hx.ne']
    have hlog2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    change Real.log 2 + L ≤ 2*L
    linarith
  have h2log0 : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith)
  have hlog2sq : (Real.log (2*x))^2 ≤ 4*L^2 := by
    calc
      _ ≤ (2*L)^2 := by gcongr
      _ = _ := by ring
  have hlog2four : (Real.log (2*x))^4 ≤ 16*L^4 := by
    calc
      _ ≤ (2*L)^4 := by gcongr
      _ = _ := by ring
  have htheta : |1-chebyshevTheta X/x| ≤ 4*Ct/L := by
    have hT := hTh X hX2
    change |chebyshevTheta X-x| ≤ Ct*s*(Real.log (2*x))^2 at hT
    calc
      _ = |(x-chebyshevTheta X)/x| := by
        congr 1
        field_simp [hx.ne'] <;> ring
      _ = |chebyshevTheta X-x|/x := by
        rw [abs_div, abs_of_nonneg hx.le, abs_sub_comm]
      _ ≤ Ct*s*(Real.log (2*x))^2/x := div_le_div_of_nonneg_right hT hx.le
      _ ≤ (Ct*s*(4*L^2))/x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2sq (by positivity)) hx.le
      _ ≤ 4*Ct/L := by
        apply (div_le_div_iff₀ hx hLp).mpr
        calc
          _ = (4*Ct*s)*L^3 := by ring
          _ ≤ (4*Ct*s)*s := mul_le_mul_of_nonneg_left (hp 3 (by decide)) (by positivity)
          _ = _ := by rw [← hss]; ring
  have hdelta : 2*primeLogDeficit X/x ≤ 2*Cd/L := by
    have hd := hDelta X hNd' hX2
    change primeLogDeficit X ≤ Cd*x/L at hd
    apply (div_le_div_iff₀ hx hLp).mpr
    have hh := (le_div_iff₀ hLp).mp hd
    nlinarith only [hh]
  have hprimePower : nonPrimeMangoldtMass X/x ≤ Ce/L := by
    have hLs : L ≤ s := by simpa only [pow_one] using hp 1 (by decide)
    apply (div_le_div_iff₀ hx hLp).mpr
    calc
      _ ≤ (Ce*s)*L := mul_le_mul_of_nonneg_right (hE X) hLp.le
      _ ≤ (Ce*s)*s := mul_le_mul_of_nonneg_left hLs (by positivity)
      _ = _ := by rw [← hss]; ring
  have hv1 : (Real.log (2*x))^2/h ≤ 4/L^2 := by
    apply (div_le_div_iff₀ hHp (sq_pos_of_pos hLp)).mpr
    calc
      _ ≤ (4*L^2)*L^2 := mul_le_mul_of_nonneg_right hlog2sq (sq_nonneg L)
      _ = 4*L^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hHlo (by norm_num)
  have hv2 : (Real.log (2*x))^4/h^2 ≤ 16/L^2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hHp) (sq_pos_of_pos hLp)).mpr
    have h6 : L^6 ≤ L^8 := pow_le_pow_right₀ (by linarith : 1≤L) (by decide)
    have hH2 : L^8 ≤ h^2 := by
      calc
        L^8 = (L^4)^2 := by ring
        _ ≤ _ := by gcongr
    calc
      _ ≤ (16*L^4)*L^2 := mul_le_mul_of_nonneg_right hlog2four (sq_nonneg L)
      _ = 16*L^6 := by ring
      _ ≤ 16*L^8 := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hH2 (by norm_num)
  have hV0 := hVar X H hX2 hHpos hHX.le
  change mangoldtWindowVariance X H ≤
    Cv*(x*h*(Real.log (2*x))^2+x*(Real.log (2*x))^4) at hV0
  have hVnorm : mangoldtWindowVariance X H/(x*h^2) ≤ 20*Cv/L^2 := by
    calc
      _ ≤ Cv*(x*h*(Real.log (2*x))^2+x*(Real.log (2*x))^4)/(x*h^2) :=
        div_le_div_of_nonneg_right hV0 (by positivity)
      _ = Cv*((Real.log (2*x))^2/h+(Real.log (2*x))^4/h^2) := by
        field_simp [hx.ne',hHp.ne'] <;> ring
      _ ≤ Cv*(4/L^2+16/L^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hv1 hv2) hCv.le
      _ = _ := by ring
  have hvariance : Real.sqrt (mangoldtWindowVariance X H/(x*h^2)) ≤
      Real.sqrt (20*Cv)/L := by
    calc
      _ ≤ Real.sqrt (20*Cv/L^2) := Real.sqrt_le_sqrt hVnorm
      _ = _ := by rw [Real.sqrt_div (by positivity : 0≤20*Cv),Real.sqrt_sq hLp.le]
  have hboundary : (2*h+1)*(1+L)/x ≤ 10/L := by
    have hb1 : 2*h+1 ≤ 5*L^4 := by linarith
    have hb2 : 1+L ≤ 2*L := by linarith
    have hb3 : (2*h+1)*(1+L) ≤ 10*L^5 := by
      calc
        _ ≤ (5*L^4)*(2*L) := mul_le_mul hb1 hb2 (by positivity) (by positivity)
        _ = _ := by ring
    apply (div_le_div_iff₀ hx hLp).mpr
    calc
      _ ≤ (10*L^5)*L := mul_le_mul_of_nonneg_right hb3 hLp.le
      _ = 10*L^6 := by ring
      _ ≤ 10*s := mul_le_mul_of_nonneg_left (hp 6 (by decide)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsx (by norm_num)
  change arithmeticBudget X H ≤ A*rate X
  unfold arithmeticBudget
  change |1-chebyshevTheta X/x| + 2*primeLogDeficit X/x +
    nonPrimeMangoldtMass X/x +
      (Real.sqrt (mangoldtWindowVariance X H/(x*h^2)) +
        (2*h+1)*(1+L)/x) ≤ _
  calc
    _ ≤ 4*Ct/L+2*Cd/L+Ce/L+(Real.sqrt (20*Cv)/L+10/L) :=
      add_le_add (add_le_add (add_le_add htheta hdelta) hprimePower)
        (add_le_add hvariance hboundary)
    _ = A*(1/L) := by dsimp [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_log_le_rate X hL hLL)
      (by dsimp [A]; positivity)

theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_arithmetic_native
    (hRH : RiemannHypothesis)
    (hCoal : BalancedCoalescenceEstimate)
    (hSieve : PrimeResidueUpper) (hCount : PrimeCountLower)
    (hSelberg : SelbergFromRH) (hCheb : ChebyshevFromRH)
    (hDynamicsScale : DynamicsScaleAbsorption) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_finite_budgets hRH hCoal hSieve hCount
    hSelberg hCheb hDynamicsScale native_arithmeticBudgetAbsorption

end AttackOnCollatz
