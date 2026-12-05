import AttackOnCollatz.FrontierNative

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Filter

namespace AttackOnCollatz

/-- Exact conservation of total input mass by the literal forward kernel. -/
theorem arithmeticPush_sum_mass (X H : ℕ) (hH : 0 < H) (a : ℕ → ℝ) :
    (∑ n ∈ starts (X+H), arithmeticPush X H a n) =
      ∑ m ∈ starts X, a m := by
  classical
  unfold arithmeticPush
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← Finset.mul_sum, arithmeticShiftKernel_column X H m hH hm, mul_one]

theorem mangoldtWindow_sum_mass (X H : ℕ) (hH : 0 < H) :
    (∑ n ∈ starts (X+H), mangoldtWindow X H n) =
      chebyshevPsi X / (X : ℝ) := by
  unfold mangoldtWindow
  rw [arithmeticPush_sum_mass X H hH]
  simp only [mangoldtInputWeight, chebyshevPsi, div_eq_mul_inv, Finset.sum_mul]

theorem uniformMass_sum_one (X H : ℕ) (hX : 0 < X) :
    (∑ n ∈ starts (X+H), uniformMass X n) = 1 := by
  have hx : (X : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hX)
  have he := integerMean_eq_uniform_sum X H (fun _ => (1 : ℝ))
  have hmean : integerMean X (fun _ => (1 : ℝ)) = 1 := by
    unfold integerMean
    rw [Finset.sum_const, nsmul_eq_mul, starts_card, mul_one]
    exact inv_mul_cancel₀ hx
  rw [hmean] at he
  simpa only [mul_one] using he.symm

/-- The window discrepancy already measures the normalization defect
of the unsmoothed von Mangoldt input. No Chebyshev error premise. -/
theorem psi_normalization_le_mangoldtWindowDefect (X H : ℕ)
    (hX : 0 < X) (hH : 0 < H) :
    |1-chebyshevPsi X/(X : ℝ)| ≤ mangoldtWindowDefect X H := by
  calc
    _ = |(∑ n ∈ starts (X+H), uniformMass X n) -
        (∑ n ∈ starts (X+H), mangoldtWindow X H n)| := by
          rw [uniformMass_sum_one X H hX, mangoldtWindow_sum_mass X H hH]
    _ = |∑ n ∈ starts (X+H), (uniformMass X n-mangoldtWindow X H n)| := by
          rw [Finset.sum_sub_distrib]
    _ ≤ ∑ n ∈ starts (X+H), |uniformMass X n-mangoldtWindow X H n| := by
          simpa only [Real.norm_eq_abs] using
            (norm_sum_le (starts (X+H)) (fun n => uniformMass X n-mangoldtWindow X H n))
    _ = mangoldtWindowDefect X H := by
          unfold mangoldtWindowDefect
          apply Finset.sum_congr rfl
          intro n hn
          exact abs_sub_comm _ _

theorem theta_normalization_le_mangoldtWindowDefect (X H : ℕ)
    (hX : 0 < X) (hH : 0 < H) :
    |1-chebyshevTheta X/(X : ℝ)| ≤
      mangoldtWindowDefect X H + nonPrimeMangoldtMass X/(X : ℝ) := by
  have he : nonPrimeMangoldtMass X = chebyshevPsi X-chebyshevTheta X := by
    rw [nonPrimeMangoldtMass_eq_psi_sub_theta, ← local_psi_eq, ← local_theta_eq]
  have hE : 0 ≤ nonPrimeMangoldtMass X/(X : ℝ) :=
    div_nonneg (nonPrimeMangoldtMass_nonneg X) (by positivity)
  have hid : 1-chebyshevTheta X/(X : ℝ) =
      (1-chebyshevPsi X/(X : ℝ))+nonPrimeMangoldtMass X/(X : ℝ) := by
    rw [he]
    ring
  rw [hid]
  calc
    _ ≤ |1-chebyshevPsi X/(X : ℝ)|+|nonPrimeMangoldtMass X/(X : ℝ)| :=
      abs_add_le _ _
    _ ≤ _ := by
      rw [abs_of_nonneg hE]
      exact add_le_add_right (psi_normalization_le_mangoldtWindowDefect X H hX hH) _

/-- Improved finite budget: the independent theta error is eliminated. -/
theorem windowDefect_le_mass_normalized_budget (X H : ℕ)
    (hX : 2 ≤ X) (hH : 0 < H) :
    windowDefect X H ≤ 2*mangoldtWindowDefect X H +
      2*primeLogDeficit X/(X : ℝ) + 2*nonPrimeMangoldtMass X/(X : ℝ) := by
  have h1 := windowDefect_le_arithmetic_defects native_primeWindowKernelIdentity X H hX hH
  have h2 := primeMangoldtDefect_le_log_budget X hX
  have h3 := theta_normalization_le_mangoldtWindowDefect X H (by omega) hH
  calc
    _ ≤ primeMangoldtDefect X + mangoldtWindowDefect X H := h1
    _ ≤ (|1-chebyshevTheta X/(X : ℝ)| + 2*primeLogDeficit X/(X : ℝ) +
          nonPrimeMangoldtMass X/(X : ℝ)) + mangoldtWindowDefect X H :=
      add_le_add_right h2 _
    _ ≤ ((mangoldtWindowDefect X H+nonPrimeMangoldtMass X/(X : ℝ)) +
          2*primeLogDeficit X/(X : ℝ)+nonPrimeMangoldtMass X/(X : ℝ)) +
          mangoldtWindowDefect X H :=
      add_le_add_right (add_le_add_right (add_le_add_right h3 _) _) _
    _ = _ := by ring

/-- The exact one-scale arithmetic frontier. This is a weaker input
than demanding a uniform Selberg estimate for every interval length. -/
def FixedWindowVarianceRate : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 16 ≤ N ∧
    ∀ X : ℕ, N ≤ X →
      Real.sqrt (mangoldtWindowVariance X (windowLength X) /
        ((X : ℝ)*(windowLength X : ℝ)^2)) ≤ C*rate X

/-- Common elementary cutoff estimate for the fixed logarithmic window. -/
theorem windowLength_lt_of_log_frame (X : ℕ) (hX : 2 ≤ X)
    (hL : 2 ≤ Real.log (X : ℝ))
    (h8 : (Real.log (X : ℝ))^8 ≤ Real.sqrt (X : ℝ)) :
    windowLength X < X := by
  let L : ℝ := Real.log (X : ℝ)
  let s : ℝ := Real.sqrt (X : ℝ)
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hx1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1≤X by omega)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr hx1
  have hss : s^2 = (X : ℝ) := Real.sq_sqrt hx.le
  have hsx : s ≤ (X : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (Real.sqrt_nonneg (X : ℝ))]
  have hL' : 2 ≤ L := hL
  have h4 : 16 ≤ L^4 := by
    calc
      16 = (2 : ℝ)^4 := by norm_num
      _ ≤ L^4 := by gcongr
  have hH : (windowLength X : ℝ) ≤ 2*L^4 := (windowLength_real_bounds X hL).2
  have h8' : L^8 ≤ s := h8
  have hh : (windowLength X : ℝ) < (X : ℝ) := by
    calc
      _ ≤ 2*L^4 := hH
      _ < L^4*L^4 := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = L^8 := by ring
      _ ≤ s := h8'
      _ ≤ _ := hsx
  exact_mod_cast hh

/-- Boundary and normalization corrections are all O(1/log X). -/
theorem fixedWindow_corrections_bound :
    ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, 16≤N ∧
      ∀ X : ℕ, N≤X →
        windowLength X < X ∧
        (2*(windowLength X : ℝ)+1)*(1+Real.log (X : ℝ))/(X : ℝ) ≤
          10*rate X ∧
        primeLogDeficit X/(X : ℝ)+nonPrimeMangoldtMass X/(X : ℝ) ≤ C*rate X := by
  obtain ⟨Cd,hCd,Nd,hDelta⟩ := native_primeLogDeficit_bound
  obtain ⟨Ce,hCe,hE⟩ := native_nonPrimeMangoldtMass_bound
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp eventual_log_frame
  refine ⟨Cd+Ce,by positivity,max 16 (max N Nd),le_max_left _ _,?_⟩
  intro X hX
  have hN' : N≤X :=
    (le_max_left N Nd).trans ((le_max_right 16 (max N Nd)).trans hX)
  have hNd' : Nd≤X :=
    (le_max_right N Nd).trans ((le_max_right 16 (max N Nd)).trans hX)
  obtain ⟨hX2,hL,hLL,h8⟩ := hN X hN'
  let x : ℝ := X
  let L : ℝ := Real.log x
  let s : ℝ := Real.sqrt x
  let H : ℝ := windowLength X
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<X by omega)
  have hx1 : 1≤x := by dsimp [x]; exact_mod_cast (show 1≤X by omega)
  have hL' : 2≤L := hL
  have hLp : 0<L := by linarith
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hs1 : 1≤s := Real.one_le_sqrt.mpr hx1
  have hss : s^2=x := Real.sq_sqrt hx.le
  have hsx : s≤x := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) hs0]
  have h8' : L^8≤s := h8
  have hp : ∀ k : ℕ, k≤8 → L^k≤s := by
    intro k hk
    exact (pow_le_pow_right₀ (by linarith : 1≤L) hk).trans h8'
  have hHhi : H≤2*L^4 := (windowLength_real_bounds X hL).2
  have h4 : 16≤L^4 := by
    calc
      16=(2 : ℝ)^4 := by norm_num
      _≤L^4 := by gcongr
  have hH0 : 0≤H := by dsimp [H]; positivity
  have hr : 1/L≤rate X := inverse_log_le_rate X hL hLL
  refine ⟨windowLength_lt_of_log_frame X hX2 hL h8,?_,?_⟩
  · have hb1 : 2*H+1≤5*L^4 := by linarith
    have hb2 : 1+L≤2*L := by linarith
    have hb3 : (2*H+1)*(1+L)≤10*L^5 := by
      calc
        _≤(5*L^4)*(2*L) := mul_le_mul hb1 hb2 (by linarith) (by positivity)
        _=_ := by ring
    change (2*H+1)*(1+L)/x≤10*rate X
    calc
      _≤10/L := by
        apply (div_le_div_iff₀ hx hLp).mpr
        calc
          _≤(10*L^5)*L := mul_le_mul_of_nonneg_right hb3 hLp.le
          _=10*L^6 := by ring
          _≤10*s := mul_le_mul_of_nonneg_left (hp 6 (by decide)) (by norm_num)
          _≤_ := mul_le_mul_of_nonneg_left hsx (by norm_num)
      _≤_ := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ)≤10)
  · have hd : primeLogDeficit X≤Cd*x/L := hDelta X hNd' hX2
    have hdelta : primeLogDeficit X/x≤Cd/L := by
      calc
        _≤(Cd*x/L)/x := div_le_div_of_nonneg_right hd hx.le
        _=_ := by field_simp [hx.ne',hLp.ne'] <;> ring
    have hLs : L≤s := by simpa only [pow_one] using hp 1 (by decide)
    have hprimePower : nonPrimeMangoldtMass X/x≤Ce/L := by
      apply (div_le_div_iff₀ hx hLp).mpr
      calc
        _≤(Ce*s)*L := mul_le_mul_of_nonneg_right (hE X) hLp.le
        _≤(Ce*s)*s := mul_le_mul_of_nonneg_left hLs (by positivity)
        _=_ := by rw [←hss]; ring
    change primeLogDeficit X/x+nonPrimeMangoldtMass X/x≤(Cd+Ce)*rate X
    calc
      _≤Cd/L+Ce/L := add_le_add hdelta hprimePower
      _=(Cd+Ce)*(1/L) := by ring
      _≤_ := mul_le_mul_of_nonneg_left hr (by positivity)

/-- The single fixed-window variance input supplies all required
arithmetic smoothing, including the missing total-mass normalization. -/
theorem primeWindowControl_of_fixedWindowVariance
    (hV : FixedWindowVarianceRate) : PrimeWindowControl := by
  obtain ⟨Cv,hCv,Nv,hNv,hvar⟩ := hV
  obtain ⟨Ce,hCe,Ne,hNe,herr⟩ := fixedWindow_corrections_bound
  refine ⟨2*(Cv+10)+2*Ce,by positivity,max Nv Ne,hNv.trans (le_max_left _ _),?_⟩
  intro X hX
  have hv := hvar X ((le_max_left Nv Ne).trans hX)
  obtain ⟨hHX,hB,hE⟩ := herr X ((le_max_right Nv Ne).trans hX)
  have hx : 2≤X := by omega
  have hh : 0<windowLength X := by unfold windowLength; omega
  let H := windowLength X
  have hM : mangoldtWindowDefect X H ≤ (Cv+10)*rate X := by
    calc
      _ ≤ Real.sqrt (mangoldtWindowVariance X H/((X : ℝ)*(H : ℝ)^2))+
          (2*(H : ℝ)+1)*(1+Real.log (X : ℝ))/(X : ℝ) :=
        native_mangoldtWindowVarianceBound X H hx hh hHX
      _ ≤ Cv*rate X+10*rate X := add_le_add hv hB
      _ = _ := by ring
  calc
    _ ≤ 2*mangoldtWindowDefect X H+
        2*primeLogDeficit X/(X : ℝ)+2*nonPrimeMangoldtMass X/(X : ℝ) :=
      windowDefect_le_mass_normalized_budget X H hx hh
    _ = 2*mangoldtWindowDefect X H+
        2*(primeLogDeficit X/(X : ℝ)+nonPrimeMangoldtMass X/(X : ℝ)) := by ring
    _ ≤ 2*((Cv+10)*rate X)+2*(Ce*rate X) :=
      add_le_add (mul_le_mul_of_nonneg_left hM (by norm_num))
        (mul_le_mul_of_nonneg_left hE (by norm_num))
    _ = _ := by ring

/-- Three literal inputs; no Chebyshev error or generic adapter. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_three_inputs
    (hCoal : BalancedCoalescenceEstimate)
    (hSieve : PrimeResidueUpper)
    (hV : FixedWindowVarianceRate) :
    TotalVariationBound :=
  totalVariation_of_controls native_finite_reindexing
    (shiftDisagreement_of_quantitative_coalescence
      native_dynamicsScaleAbsorption hCoal hSieve native_primeCountLower)
    (primeWindowControl_of_fixedWindowVariance hV)

end AttackOnCollatz
