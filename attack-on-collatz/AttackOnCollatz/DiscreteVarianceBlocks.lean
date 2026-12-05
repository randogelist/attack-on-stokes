import AttackOnCollatz.FixedVarianceProvider
import AttackOnCollatz.SpectralGram

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open scoped BigOperators Interval Topology

namespace AttackOnCollatz

/-- Actual real Chebyshev function, with the right-continuous
integer-cutoff convention in the B-tier record. -/
def realPsi (x : ℝ) : ℝ := chebyshevPsi ⌊x⌋₊

def realWindowError (h : ℕ) (x : ℝ) : ℝ :=
  realPsi (x+(h : ℝ))-realPsi x-(h : ℝ)

theorem realWindowError_cell (h n : ℕ) (x : ℝ)
    (hx : x∈Ico (n : ℝ) ((n : ℝ)+1)) :
    realWindowError h x=intervalError h n := by
  have hx0 : 0≤x := (Nat.cast_nonneg n).trans hx.1
  have hf : ⌊x⌋₊=n := (Nat.floor_eq_iff hx0).mpr hx
  have hf' : ⌊x+(h : ℝ)⌋₊=n+h := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    push_cast
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  simp only [realWindowError,realPsi,hf,hf',intervalError]

theorem realWindow_cell_integrable (h n : ℕ) :
    IntervalIntegrable (fun x => (realWindowError h x)^2) volume
      (n : ℝ) ((n : ℝ)+1) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr
  have hconst : IntegrableOn (fun _ : ℝ => (intervalError h n)^2)
      (Ioo (n : ℝ) ((n : ℝ)+1)) volume := integrableOn_const
  apply hconst.congr_fun _ measurableSet_Ioo
  intro x hx
  rw [realWindowError_cell h n x ⟨hx.1.le,hx.2⟩]

/-- No Riemann-sum or point-sampling loss: each integer cell is exact. -/
theorem realWindow_cell_integral (h n : ℕ) :
    (∫ x in (n : ℝ)..((n : ℝ)+1),(realWindowError h x)^2)=
      (intervalError h n)^2 := by
  rw [intervalIntegral.integral_of_le (by linarith),integral_Ioc_eq_integral_Ioo]
  calc
    _=∫ _x in Ioo (n : ℝ) ((n : ℝ)+1),(intervalError h n)^2 := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro x hx
      rw [realWindowError_cell h n x ⟨hx.1.le,hx.2⟩]
    _=∫ _x in Ioc (n : ℝ) ((n : ℝ)+1),(intervalError h n)^2 :=
      integral_Ioc_eq_integral_Ioo.symm
    _=∫ _x in (n : ℝ)..((n : ℝ)+1),(intervalError h n)^2 :=
      (intervalIntegral.integral_of_le (by linarith)).symm
    _=_ := by simp

theorem realWindow_integral_eq_sum (h a b : ℕ) (hab : a≤b) :
    (∫ x in (a : ℝ)..(b : ℝ),(realWindowError h x)^2)=
      ∑ n∈Finset.Ico a b,(intervalError h n)^2 := by
  have hi := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (f := fun x => (realWindowError h x)^2)
    (a := fun n : ℕ => (n : ℝ)) hab
    (fun n _ => by simpa only [Nat.cast_add,Nat.cast_one] using realWindow_cell_integrable h n)
  rw [←hi]
  apply Finset.sum_congr rfl
  intro n hn
  simpa only [Nat.cast_add,Nat.cast_one] using realWindow_cell_integral h n

theorem actual_variance_eq_integral (X h : ℕ) :
    mangoldtWindowVariance X h =
      ∫ x in (1 : ℝ)..((X+1 : ℕ) : ℝ),(realWindowError h x)^2 := by
  rw [realWindow_integral_eq_sum h 1 (X+1) (by omega)]
  have he : starts X=Finset.Ico 1 (X+1) := by
    ext n
    simp only [starts,Finset.mem_Icc,Finset.mem_Ico]
    omega
  unfold mangoldtWindowVariance intervalError
  rw [he]

/-- The precise classical block estimate from sections 7--9 of the TXT.
It is an explicit analytic provider, not an asserted axiom. -/
def ContinuousDyadicVarianceBound : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ y h : ℕ, 2≤y → 1≤h → h≤y →
    (∫ x in (y : ℝ)..((2*y : ℕ) : ℝ),(realWindowError h x)^2) ≤
      C*((y : ℝ)*(h : ℝ)*(Real.log (2*(y : ℝ)))^2+
        (y : ℝ)*(Real.log (2*(y : ℝ)))^4)

def DiscreteDyadicVarianceBound : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ y h : ℕ, 2≤y → 1≤h → h≤y →
    (∑ n∈Finset.Ico y (2*y),(intervalError h n)^2) ≤
      C*((y : ℝ)*(h : ℝ)*(Real.log (2*(y : ℝ)))^2+
        (y : ℝ)*(Real.log (2*(y : ℝ)))^4)

theorem discreteDyadicVariance_of_continuous (hC : ContinuousDyadicVarianceBound) :
    DiscreteDyadicVarianceBound := by
  obtain ⟨C,hC,h⟩ := hC
  refine ⟨C,hC,?_⟩
  intro y hwin hy hh hhy
  rw [← realWindow_integral_eq_sum hwin y (2*y) (by omega)]
  exact h y hwin hy hh hhy

/-- Bound the first O(h) windows directly, without invoking Selberg
in the inadmissible region x<h. -/
theorem small_prefix_variance (N h : ℕ) (hh : 1≤h) (hN : N≤2*h) :
    (∑ n∈starts N,(intervalError h n)^2)≤
      2*(h : ℝ)^3*(1+Real.log (3*(h : ℝ)))^2 := by
  have hhR : 0<(h : ℝ) := by exact_mod_cast hh
  have hL : 0≤Real.log (3*(h : ℝ)) :=
    Real.log_nonneg (by linarith)
  have hpoint : ∀ n∈starts N,
      (intervalError h n)^2≤(h : ℝ)^2*(1+Real.log (3*(h : ℝ)))^2 := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    let I := Finset.Icc (n+1) (n+h)
    let S := ∑ m∈I,ArithmeticFunction.vonMangoldt m
    have hS0 : 0≤S :=
      Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hS : S≤(h : ℝ)*Real.log (3*(h : ℝ)) := by
      calc
        _≤∑ _m∈I,Real.log (3*(h : ℝ)) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm' := Finset.mem_Icc.mp hm
          have hm0 : 0<(m : ℝ) := by exact_mod_cast (show 0<m by omega)
          have hmle : (m : ℝ)≤3*(h : ℝ) := by
            exact_mod_cast (show m≤3*h by omega)
          exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hm0 hmle)
        _=_ := by
          rw [Finset.sum_const,nsmul_eq_mul]
          have hc : I.card=h := by dsimp [I]; rw [Nat.card_Icc]; omega
          rw [hc]
    have he : intervalError h n=S-(h : ℝ) := by
      unfold intervalError
      rw [psi_interval_difference]
    have hab : |intervalError h n|≤(h : ℝ)*(1+Real.log (3*(h : ℝ))) := by
      rw [he]
      apply abs_le.mpr
      constructor <;> nlinarith only [hS,hS0,hhR,mul_nonneg hhR.le hL]
    calc
      _=|intervalError h n|^2 := (sq_abs _).symm
      _≤((h : ℝ)*(1+Real.log (3*(h : ℝ))))^2 := by gcongr
      _=_ := by ring
  calc
    _≤∑ _n∈starts N,(h : ℝ)^2*(1+Real.log (3*(h : ℝ)))^2 :=
      Finset.sum_le_sum hpoint
    _=(N : ℝ)*((h : ℝ)^2*(1+Real.log (3*(h : ℝ)))^2) := by
      rw [Finset.sum_const,nsmul_eq_mul,starts_card]
    _≤(2*(h : ℝ))*((h : ℝ)^2*(1+Real.log (3*(h : ℝ)))^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)
    _=_ := by ring

/-- Dyadic summation by strong induction on the literal cutoff.
The split y=floor(N/2)+1 avoids losing the final integer cell. -/
theorem full_variance_budget_of_blocks (hB : DiscreteDyadicVarianceBound) :
    ∃ C : ℝ, 0<C ∧ ∀ X h : ℕ, 2≤X → 1≤h → h≤X →
      mangoldtWindowVariance X h≤
        2*(h : ℝ)^3*(1+Real.log (3*(h : ℝ)))^2+
        2*C*(X : ℝ)*((h : ℝ)*(Real.log (2*(X : ℝ)))^2+
          (Real.log (2*(X : ℝ)))^4) := by
  obtain ⟨C,hC,hblock⟩ := hB
  refine ⟨C,hC,?_⟩
  intro X h hX hh hHX
  let L := Real.log (2*(X : ℝ))
  let A : ℝ := C*((h : ℝ)*L^2+L^4)
  let B : ℝ := 2*(h : ℝ)^3*(1+Real.log (3*(h : ℝ)))^2
  have hA : 0≤A := by dsimp [A]; positivity
  have hB0 : 0≤B := by dsimp [B]; positivity
  have hmain : ∀ N≤X, (∑ n∈starts N,(intervalError h n)^2)≤B+2*A*(N : ℝ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hNX
      by_cases hsmall : N≤2*h
      · exact (small_prefix_variance N h hh hsmall).trans
          (le_add_of_nonneg_right (by positivity : 0≤2*A*(N : ℝ)))
      · let Y := N/2
        let y := Y+1
        have hYlt : Y<N := by dsimp [Y]; omega
        have hy : 2≤y := by dsimp [y,Y]; omega
        have hhy : h≤y := by dsimp [y,Y]; omega
        have hyN : y≤N := by dsimp [y,Y]; omega
        have hYle : Y≤N := hYlt.le
        have hsub : starts Y⊆starts N := by
          intro n hn
          have hn' := Finset.mem_Icc.mp hn
          exact Finset.mem_Icc.mpr ⟨hn'.1,hn'.2.trans hYle⟩
        have hdiff : starts N \ starts Y=Finset.Icc y N := by
          ext n
          simp only [starts,Finset.mem_sdiff,Finset.mem_Icc,y]
          omega
        have hsplit : (∑ n∈Finset.Icc y N,(intervalError h n)^2)+
            (∑ n∈starts Y,(intervalError h n)^2)=
            ∑ n∈starts N,(intervalError h n)^2 := by
          rw [←hdiff]
          exact Finset.sum_sdiff hsub
        have htail : (∑ n∈Finset.Icc y N,(intervalError h n)^2)≤A*(y : ℝ) := by
          have hi : Finset.Icc y N⊆Finset.Ico y (2*y) := by
            intro n hn
            have hn' := Finset.mem_Icc.mp hn
            exact Finset.mem_Ico.mpr ⟨hn'.1,by dsimp [y,Y] at *; omega⟩
          have hlog0 : 0≤Real.log (2*(y : ℝ)) :=
            Real.log_nonneg (by exact_mod_cast (show 1≤2*y by omega))
          have hlog : Real.log (2*(y : ℝ))≤L := by
            exact Real.log_le_log (by positivity)
              (by exact_mod_cast Nat.mul_le_mul_left 2 (hyN.trans hNX))
          calc
            _≤∑ n∈Finset.Ico y (2*y),(intervalError h n)^2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => sq_nonneg _)
            _≤C*((y : ℝ)*(h : ℝ)*(Real.log (2*(y : ℝ)))^2+
                (y : ℝ)*(Real.log (2*(y : ℝ)))^4) :=
              hblock y h hy hh hhy
            _≤C*((y : ℝ)*(h : ℝ)*L^2+(y : ℝ)*L^4) := by gcongr
            _=_ := by dsimp [A]; ring
        have hprev := ih Y hYlt (hYle.trans hNX)
        have hlen : 2*(Y : ℝ)+(y : ℝ)≤2*(N : ℝ) := by
          exact_mod_cast (show 2*Y+y≤2*N by dsimp [y,Y]; omega)
        rw [←hsplit]
        calc
          _≤A*(y : ℝ)+(B+2*A*(Y : ℝ)) := add_le_add htail hprev
          _=B+A*(2*(Y : ℝ)+(y : ℝ)) := by ring
          _≤B+A*(2*(N : ℝ)) := add_le_add_left (mul_le_mul_of_nonneg_left hlen hA) _
          _=_ := by ring
  have he := hmain X le_rfl
  change mangoldtWindowVariance X h≤B+2*A*(X : ℝ) at he
  calc
    _≤_ := he
    _=_ := by dsimp [B,A,L]; ring

/-- The stronger one-scale rate from the TXT, before comparison with the
Collatz coalescence rate. -/
def FixedWindowStrongVariance : Prop :=
  ∃ C : ℝ, 0<C ∧ ∃ N : ℕ, 16≤N ∧ ∀ X≥N,
    mangoldtWindowVariance X (windowLength X) /
      ((X : ℝ)*(windowLength X : ℝ)^2) ≤ C/(Real.log (X : ℝ))^2

theorem strongFixedVariance_of_blocks (hB : DiscreteDyadicVarianceBound) :
    FixedWindowStrongVariance := by
  obtain ⟨C,hC,hbudget⟩ := full_variance_budget_of_blocks hB
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp eventual_log_frame
  refine ⟨36+40*C,by positivity,max 16 N,le_max_left _ _,?_⟩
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
  obtain ⟨hlo,hhi⟩ := windowLength_real_bounds X hL
  change L^4≤h at hlo
  change h≤2*L^4 at hhi
  have hh : 0<h := lt_of_lt_of_le (by positivity : 0<L^4) hlo
  have hhN : 1≤H := by exact_mod_cast hh
  have hHX : H<X := windowLength_lt_of_log_frame X hX2 hL h8
  have hhx : h≤x := by exact_mod_cast hHX.le
  have h8x : L^8≤x := by
    have hs0 : 0≤Real.sqrt x := Real.sqrt_nonneg _
    have hs1 : 1≤Real.sqrt x := Real.one_le_sqrt.mpr hx1
    have hss : (Real.sqrt x)^2=x := Real.sq_sqrt hx.le
    have hsx : Real.sqrt x≤x := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
    exact (show L^8≤Real.sqrt x from h8).trans hsx
  have hlog2 : Real.log (2*x)≤2*L := by
    rw [Real.log_mul (by norm_num) hx.ne']
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    change Real.log 2+L≤2*L
    linarith
  have hlog2n : 0≤Real.log (2*x) := Real.log_nonneg (by linarith)
  have hlog3 : 1+Real.log (3*h)≤3*L := by
    have hm := Real.log_le_log (by positivity : 0<3*h)
      (mul_le_mul_of_nonneg_left hhx (by norm_num : (0:ℝ)≤3))
    rw [Real.log_mul (by norm_num) hx.ne'] at hm
    have h3 := Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)
    change Real.log (3*h)≤Real.log 3+L at hm
    linarith
  have hh1 : 1≤h := by exact_mod_cast hhN
  have hlog3n : 0≤1+Real.log (3*h) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have h2sq : (Real.log (2*x))^2≤4*L^2 := by
    calc
      _≤(2*L)^2 := by gcongr
      _=_ := by ring
  have h2four : (Real.log (2*x))^4≤16*L^4 := by
    calc
      _≤(2*L)^4 := by gcongr
      _=_ := by ring
  have h3sq : (1+Real.log (3*h))^2≤9*L^2 := by
    calc
      _≤(3*L)^2 := by gcongr
      _=_ := by ring
  have hsmall : 2*h^3*(1+Real.log (3*h))^2/(x*h^2)≤36/L^2 := by
    calc
      _≤2*h^3*(9*L^2)/(x*h^2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3sq (by positivity)) (by positivity)
      _=18*h*L^2/x := by field_simp [hx.ne',hh.ne'] <;> ring
      _≤36*L^6/x := by
        apply div_le_div_of_nonneg_right _ hx.le
        calc
          _≤18*(2*L^4)*L^2 := by gcongr
          _=_ := by ring
      _≤_ := by
        apply (div_le_div_iff₀ hx (sq_pos_of_pos hLp)).mpr
        calc
          _=36*L^8 := by ring
          _≤_ := mul_le_mul_of_nonneg_left h8x (by norm_num)
  have hv1 : (Real.log (2*x))^2/h≤4/L^2 := by
    apply (div_le_div_iff₀ hh (sq_pos_of_pos hLp)).mpr
    calc
      _≤(4*L^2)*L^2 := mul_le_mul_of_nonneg_right h2sq (sq_nonneg L)
      _=4*L^4 := by ring
      _≤_ := mul_le_mul_of_nonneg_left hlo (by norm_num)
  have hv2 : (Real.log (2*x))^4/h^2≤16/L^2 := by
    have h6 : L^6≤L^8 := pow_le_pow_right₀ (by linarith : 1≤L) (by decide)
    have hH2 : L^8≤h^2 := by
      calc
        L^8=(L^4)^2 := by ring
        _≤_ := by gcongr
    apply (div_le_div_iff₀ (sq_pos_of_pos hh) (sq_pos_of_pos hLp)).mpr
    calc
      _≤(16*L^4)*L^2 := mul_le_mul_of_nonneg_right h2four (sq_nonneg L)
      _=16*L^6 := by ring
      _≤16*L^8 := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _≤_ := mul_le_mul_of_nonneg_left hH2 (by norm_num)
  have hmain : 2*C*x*(h*(Real.log (2*x))^2+(Real.log (2*x))^4)/(x*h^2)
      ≤40*C/L^2 := by
    calc
      _=2*C*((Real.log (2*x))^2/h+(Real.log (2*x))^4/h^2) := by
        field_simp [hx.ne',hh.ne'] <;> ring
      _≤2*C*(4/L^2+16/L^2) := mul_le_mul_of_nonneg_left (add_le_add hv1 hv2) (by positivity)
      _=_ := by ring
  have hbud := hbudget X H hX2 hhN hHX.le
  change mangoldtWindowVariance X H≤
    2*h^3*(1+Real.log (3*h))^2+
      2*C*x*(h*(Real.log (2*x))^2+(Real.log (2*x))^4) at hbud
  change mangoldtWindowVariance X H/(x*h^2)≤(36+40*C)/L^2
  calc
    _≤(2*h^3*(1+Real.log (3*h))^2+
        2*C*x*(h*(Real.log (2*x))^2+(Real.log (2*x))^4))/(x*h^2) :=
      div_le_div_of_nonneg_right hbud (by positivity)
    _=2*h^3*(1+Real.log (3*h))^2/(x*h^2)+
        2*C*x*(h*(Real.log (2*x))^2+(Real.log (2*x))^4)/(x*h^2) := add_div _ _ _
    _≤36/L^2+40*C/L^2 := add_le_add hsmall hmain
    _=_ := by ring

theorem fixedWindowVarianceRate_of_strong (hS : FixedWindowStrongVariance) :
    FixedWindowVarianceRate := by
  obtain ⟨C,hC,N,hN,hS⟩ := hS
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.mp eventual_log_frame
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,max N M,
    hN.trans (le_max_left _ _),?_⟩
  intro X hX
  obtain ⟨_,hL,hLL,_⟩ := hM X ((le_max_right N M).trans hX)
  have hLp : 0<Real.log (X : ℝ) := by linarith
  calc
    _≤Real.sqrt (C/(Real.log (X : ℝ))^2) :=
      Real.sqrt_le_sqrt (hS X ((le_max_left N M).trans hX))
    _=Real.sqrt C/Real.log (X : ℝ) := by rw [Real.sqrt_div hC.le,Real.sqrt_sq hLp.le]
    _=Real.sqrt C*(1/Real.log (X : ℝ)) := by ring
    _≤_ := mul_le_mul_of_nonneg_left (inverse_log_le_rate X hL hLL) (Real.sqrt_nonneg _)

theorem fixedWindowVarianceRate_of_continuousBlocks (hB : ContinuousDyadicVarianceBound) :
    FixedWindowVarianceRate :=
  fixedWindowVarianceRate_of_strong
    (strongFixedVariance_of_blocks (discreteDyadicVariance_of_continuous hB))

end AttackOnCollatz
