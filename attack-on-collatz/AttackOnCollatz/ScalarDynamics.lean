import AttackOnCollatz.ScalarArithmetic

set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnCollatz

/-- Elementary geometric growth; it suffices to absorb the exceptional
prefix count without formalizing a real-valued exponential asymptotic. -/
theorem half_linear_le_three_halves_pow (u : ℕ) :
    1+(u : ℝ)/2 ≤ (3/2 : ℝ)^u := by
  induction u with
  | zero => norm_num
  | succ u ih =>
      rw [Nat.cast_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_right ih (by norm_num : 0 ≤ (3/2 : ℝ))
      have hu : 0 ≤ (u : ℝ) := by positivity
      linarith

theorem two_thirds_pow_le_inverse (u : ℕ) :
    (2/3 : ℝ)^u ≤ 2/((u : ℝ)+1) := by
  have h : (u : ℝ)+1 ≤ 2*((3/2 : ℝ)^u) := by
    linarith [half_linear_le_three_halves_pow u]
  apply (le_div_iff₀ (by positivity : 0 < (u : ℝ)+1)).mpr
  calc
    _ ≤ (2/3 : ℝ)^u*(2*(3/2 : ℝ)^u) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = 2*((2/3 : ℝ)^u*(3/2 : ℝ)^u) := by ring
    _ = 2 := by rw [← mul_pow]; norm_num

theorem square_depth_le_two_pow (u : ℕ) :
    ((u : ℝ)+1)^2 ≤ 4*(2 : ℝ)^u := by
  induction u with
  | zero => norm_num
  | succ u ih =>
      by_cases h : u < 2
      · interval_cases u <;> norm_num
      · have hu : 2 ≤ (u : ℝ) := by exact_mod_cast (show 2≤u by omega)
        have hsq : ((u : ℝ)+2)^2 ≤ 2*((u : ℝ)+1)^2 := by
          nlinarith [sq_nonneg ((u : ℝ)-2)]
        rw [Nat.cast_succ, pow_succ]
        calc
          _ = ((u : ℝ)+2)^2 := by ring
          _ ≤ 2*((u : ℝ)+1)^2 := hsq
          _ ≤ 2*(4*(2 : ℝ)^u) := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = _ := by ring

/-- The selected 50u-step prefix has an exponentially small heavy fraction.
A weak inverse-depth bound already suffices for the frontier rate. -/
theorem heavyFractionBound_five_le_inverse (u : ℕ) :
    heavyFractionBound (5*u) ≤ 1/((u : ℝ)+1) := by
  let q : ℝ := (3 : ℝ)^50 / ((2 : ℝ)^30*(2 : ℝ)^50)
  have hq : q ≤ 2/3 := by dsimp [q]; norm_num
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hqpow : q^u ≤ (2/3 : ℝ)^u := by gcongr
  have he : heavyFractionBound (5*u) = (1/2 : ℝ)*q^u := by
    unfold heavyFractionBound
    rw [show 10*(5*u)=50*u by omega, show 6*(5*u)+1=30*u+1 by omega]
    rw [pow_succ (2 : ℝ) (30*u), pow_mul (3 : ℝ) 50 u,
      pow_mul (2 : ℝ) 30 u, pow_mul (2 : ℝ) 50 u]
    dsimp [q]
    rw [div_pow, mul_pow]
    field_simp <;> ring
  rw [he]
  calc
    _ ≤ (1/2 : ℝ)*(2/3 : ℝ)^u :=
      mul_le_mul_of_nonneg_left hqpow (by norm_num)
    _ ≤ (1/2 : ℝ)*(2/((u : ℝ)+1)) :=
      mul_le_mul_of_nonneg_left (two_thirds_pow_le_inverse u) (by norm_num)
    _ = _ := by ring

/-- Select the exact depth by an integer logarithm. -/
theorem scaleDepth_exists (X : ℕ) (hX : (2 : ℕ)^100 ≤ X) :
    ∃ u : ℕ, 0<u ∧ (2 : ℕ)^(100*u)≤X ∧
      Real.log (X : ℝ) ≤ 100*((u : ℝ)+1) := by
  let b : ℕ := 2^100
  let u := Nat.log b X
  have hb : 1 < b := by dsimp [b]; norm_num
  have hx0 : X ≠ 0 := by
    have hh : 0 < (2 : ℕ)^100 := by positivity
    omega
  have hu : 0 < u := by
    have hbu : b^1 ≤ X := by simpa [b] using hX
    have h1 : 1 ≤ Nat.log b X := (Nat.le_log_iff_pow_le hb hx0).2 hbu
    exact h1
  have hpow : b^u ≤ X := Nat.pow_log_le_self b hx0
  have hnext : X < b^(u+1) := Nat.lt_pow_succ_log_self hb X
  have hscale : (2 : ℕ)^(100*u) ≤ X := by
    rw [pow_mul]
    exact hpow
  have hnext' : X < (2 : ℕ)^(100*(u+1)) := by
    rw [pow_mul]
    exact hnext
  have hx : 0 < (X : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hx0)
  have hnextR : (X : ℝ) < (2 : ℝ)^(100*(u+1)) := by exact_mod_cast hnext'
  have hl := Real.log_lt_log hx hnextR
  rw [Real.log_pow] at hl
  push_cast at hl
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  refine ⟨u,hu,hscale,?_⟩
  apply hl.le.trans
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hlog2 (by positivity : 0≤100*((u : ℝ)+1)))

theorem scaleBarrier_upper_mul (X u : ℕ) (hscale : (2 : ℕ)^(100*u)≤X) :
    ((scaleBarrier X u : ℝ)+2)*(2 : ℝ)^u ≤ 5*(X : ℝ) := by
  have hd : (2 : ℕ)^u ≤ X :=
    (Nat.pow_le_pow_of_le (by omega) (show u≤100*u by omega)).trans hscale
  have hl : (2 : ℕ)^(50*u) ≤ X :=
    (Nat.pow_le_pow_of_le (by omega) (show 50*u≤100*u by omega)).trans hscale
  have hd' : (2 : ℝ)^u ≤ (X : ℝ) := by exact_mod_cast hd
  have hl' : (2 : ℝ)^(50*u) ≤ (X : ℝ) := by exact_mod_cast hl
  let q := (X+2^(50*u))/2^u
  have hm := Nat.mod_add_div (X+2^(50*u)) (2^u)
  have hq : 2^u*q ≤ X+2^(50*u) := by
    dsimp [q]
    omega
  have hq' : (2 : ℝ)^u*(q : ℝ) ≤ (X : ℝ)+(2 : ℝ)^(50*u) := by
    exact_mod_cast hq
  have hB : scaleBarrier X u = q+1 := rfl
  calc
    _ = (2 : ℝ)^u*(q : ℝ)+3*(2 : ℝ)^u := by
      rw [hB, Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ ((X : ℝ)+(2 : ℝ)^(50*u))+3*(X : ℝ) :=
      add_le_add hq' (mul_le_mul_of_nonneg_left hd' (by norm_num))
    _ ≤ _ := by linarith

/-- The coalescence numerator at the fixed logarithmic window is no
larger than a constant times log log X. -/
theorem coalescenceRate_le_frontier (X u : ℕ)
    (hL : 2≤Real.log (X : ℝ))
    (hLL : 1≤Real.log (Real.log (X : ℝ)))
    (hlogU : Real.log (X : ℝ)≤100*((u : ℝ)+1)) :
    coalescenceRate u (windowLength X) ≤ Real.sqrt 700 * rate X := by
  let L := Real.log (X : ℝ)
  let U := (u : ℝ)+1
  let H : ℝ := windowLength X
  have hLp : 0<L := by dsimp [L]; linarith
  have hUp : 0<U := by dsimp [U]; positivity
  have h4 : 16≤L^4 := by
    calc
      16=(2 : ℝ)^4 := by norm_num
      _≤L^4 := by have : 2≤L := hL; gcongr
  have hH : H≤2*L^4 := (windowLength_real_bounds X hL).2
  have h3 : 2+H≤3*L^4 := by linarith
  have hl := Real.log_le_log (by positivity : 0<2+H) h3
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  have hlog3 : Real.log 3 ≤ 2 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<3 by norm_num)]
  have hLL' : 1≤Real.log L := hLL
  have hn : 1+Real.log (2+H)≤7*Real.log L := by
    norm_num at hl
    linarith
  have hratio : (1+Real.log (2+H))/U ≤ 700*(Real.log L/L) := by
    calc
      _ ≤ (7*Real.log L)/U := div_le_div_of_nonneg_right hn hUp.le
      _ = (7*Real.log L)*(1/U) := by ring
      _ ≤ (7*Real.log L)*(100/L) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact (div_le_div_iff₀ hUp hLp).mpr (by simpa using hlogU)
      _ = _ := by ring
  change Real.sqrt ((1+Real.log (2+H))/U) ≤ _
  calc
    _ ≤ Real.sqrt (700*(Real.log L/L)) := Real.sqrt_le_sqrt hratio
    _ = _ := by rw [Real.sqrt_mul (by norm_num : 0≤(700 : ℝ))]; rfl

/-- Explicit scalar absorption of all three finite dynamical error terms.
Only the existing prime-count lower bound is used. -/
theorem native_dynamicsScaleAbsorption : DynamicsScaleAbsorption := by
  intro hCount C K hC hK
  obtain ⟨c,hc,hcount⟩ := hCount
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp eventual_log_frame
  let A : ℝ := 400000/c + 100*C + C*K*Real.sqrt 700
  refine ⟨A,by dsimp [A]; positivity,max 16 (max N (2^100)),le_max_left _ _,?_⟩
  intro X hX
  have hNX : N≤X :=
    (le_max_left N (2^100)).trans ((le_max_right 16 (max N (2^100))).trans hX)
  have hXpow : (2 : ℕ)^100≤X :=
    (le_max_right N (2^100)).trans ((le_max_right 16 (max N (2^100))).trans hX)
  obtain ⟨hX2,hL,hLL,_⟩ := hN X hNX
  obtain ⟨u,hu,hscale,hlogU⟩ := scaleDepth_exists X hXpow
  refine ⟨u,hu,hscale,?_⟩
  let x : ℝ := X
  let L : ℝ := Real.log x
  let U : ℝ := (u : ℝ)+1
  let D : ℝ := (2 : ℝ)^u
  let P : ℝ := (primesUpTo X).card
  let B : ℝ := scaleBarrier X u
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<X by omega)
  have hx2 : 2≤x := by dsimp [x]; exact_mod_cast hX2
  have hLp : 0<L := by dsimp [L]; linarith
  have hUp : 0<U := by dsimp [U]; positivity
  have hDp : 0<D := by dsimp [D]; positivity
  have hPp : 0<P := by dsimp [P]; exact_mod_cast (primes_card_pos hX2)
  have hLU : L≤100*U := hlogU
  have hlog2p : 0<Real.log (2*x) := Real.log_pos (by linarith)
  have hlog2 : Real.log (2*x)≤2*L := by
    rw [Real.log_mul (by norm_num) hx.ne']
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    have hL' : 2≤L := hL
    change Real.log 2+L≤2*L
    linarith
  have hcount' : c*x/Real.log (2*x) ≤ P := hcount X hX2
  have hcountmul : c*x ≤ P*Real.log (2*x) :=
    (div_le_iff₀ hlog2p).mp hcount'
  have hBU : (B+2)*D≤5*x := scaleBarrier_upper_mul X u hscale
  have hpoly : U^2≤4*D := square_depth_le_two_pow u
  have hinv : 1/U≤100/L := (div_le_div_iff₀ hUp hLp).mpr (by simpa using hLU)
  have hsmall : B/P+2/P≤(400000/c)*(1/L) := by
    calc
      _ = (B+2)/P := by ring
      _ ≤ 10*L/(c*D) := by
        apply (div_le_div_iff₀ hPp (mul_pos hc hDp)).mpr
        calc
          _ = c*((B+2)*D) := by ring
          _ ≤ c*(5*x) := mul_le_mul_of_nonneg_left hBU hc.le
          _ = 5*(c*x) := by ring
          _ ≤ 5*(P*Real.log (2*x)) :=
            mul_le_mul_of_nonneg_left hcountmul (by norm_num)
          _ ≤ 5*(P*(2*L)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog2 hPp.le) (by norm_num)
          _ = _ := by ring
      _ ≤ 1000*U/(c*D) := by
        apply div_le_div_of_nonneg_right _ (mul_nonneg hc.le hDp.le)
        linarith
      _ ≤ 4000/(c*U) := by
        apply (div_le_div_iff₀ (mul_pos hc hDp) (mul_pos hc hUp)).mpr
        calc
          _ = (1000*c)*U^2 := by ring
          _ ≤ (1000*c)*(4*D) := mul_le_mul_of_nonneg_left hpoly (by positivity)
          _ = _ := by ring
      _ = (4000/c)*(1/U) := by ring
      _ ≤ (4000/c)*(100/L) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  have hheavy : C*heavyFractionBound (5*u) ≤ (100*C)*(1/L) := by
    calc
      _ ≤ C*(1/U) := mul_le_mul_of_nonneg_left (heavyFractionBound_five_le_inverse u) hC.le
      _ ≤ C*(100/L) := mul_le_mul_of_nonneg_left hinv hC.le
      _ = _ := by ring
  have hcoal : C*K*coalescenceRate u (windowLength X) ≤
      (C*K*Real.sqrt 700)*rate X := by
    calc
      _ ≤ (C*K)*(Real.sqrt 700*rate X) :=
        mul_le_mul_of_nonneg_left (coalescenceRate_le_frontier X u hL hLL hlogU)
          (mul_nonneg hC.le hK.le)
      _ = _ := by ring
  have hr := inverse_log_le_rate X hL hLL
  change 1/L≤rate X at hr
  change dynamicsBudget X (windowLength X) u C K≤A*rate X
  unfold dynamicsBudget
  change B/P+C*heavyFractionBound (5*u)+
    C*K*coalescenceRate u (windowLength X)+2/P ≤ _
  calc
    _ = (B/P+2/P)+C*heavyFractionBound (5*u)+
      C*K*coalescenceRate u (windowLength X) := by ring
    _ ≤ (400000/c)*(1/L)+(100*C)*(1/L)+(C*K*Real.sqrt 700)*rate X :=
      add_le_add (add_le_add hsmall hheavy) hcoal
    _ ≤ (400000/c)*rate X+(100*C)*rate X+(C*K*Real.sqrt 700)*rate X :=
      add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left hr (by positivity))
        (mul_le_mul_of_nonneg_left hr (by positivity))) le_rfl
    _ = _ := by dsimp [A]; ring

/-- Both scalar absorption premises are replaced by actual proof bodies.
The remaining analytic literature/sieve/RH inputs are still explicit.
This is a soft-A candidate only, pending native work and exact audits. -/
theorem AHVRPNT_COLLATZ_TOTAL_VARIATION_scalar_native
    (hRH : RiemannHypothesis)
    (hCoal : BalancedCoalescenceEstimate)
    (hSieve : PrimeResidueUpper) (hCount : PrimeCountLower)
    (hSelberg : SelbergFromRH) (hCheb : ChebyshevFromRH) :
    TotalVariationBound :=
  AHVRPNT_COLLATZ_TOTAL_VARIATION_arithmetic_native hRH hCoal hSieve hCount
    hSelberg hCheb native_dynamicsScaleAbsorption

end AttackOnCollatz
