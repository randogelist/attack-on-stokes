import AttackOnCollatz.SieveHarmonic

set_option autoImplicit false
noncomputable section

namespace AttackOnCollatz

/-- Scalar cutoff for the explicit square sieve. The constant 144 is
deliberately nonoptimal; the estimate is uniform over all dyadic rows. -/
theorem dyadicClassCount_uniform_bound (X t r : ℕ)
    (hX : 2≤X) (hscale : (2^t : ℕ)^2≤X) (hr : r<2^t) :
    (dyadicClassCount X t r : ℝ) ≤
      144*(X : ℝ)/((2 : ℝ)^t*Real.log (2*(X : ℝ))) := by
  let x : ℝ := X
  let q : ℝ := (2 : ℝ)^t
  let Y : ℝ := x/q
  let L : ℝ := Real.log Y
  let L₂ : ℝ := Real.log (2*x)
  have hx2 : 2≤x := by dsimp [x]; exact_mod_cast hX
  have hx : 0<x := by linarith
  have hq1 : 1≤q := by
    dsimp [q]
    exact one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hq : 0<q := by linarith
  have hscaleR : q^2≤x := by
    dsimp [q,x]
    exact_mod_cast hscale
  have hqY : q≤Y := by
    change q≤x/q
    apply (le_div_iff₀ hq).mpr
    simpa only [pow_two] using hscaleR
  have hY1 : 1<Y := by
    by_contra hn
    have hYle : Y≤1 := le_of_not_gt hn
    have hqle : q≤1 := hqY.trans hYle
    have hY0 : 0≤Y := by linarith
    have hm : q*Y≤1*1 := mul_le_mul hqle hYle hY0 (by norm_num)
    have hEq : q*Y=x := by
      dsimp [Y]
      field_simp [hq.ne']
    rw [hEq] at hm
    linarith
  have hY : 0<Y := by linarith
  have hL : 0<L := Real.log_pos hY1
  have hL₂ : 0<L₂ := Real.log_pos (by linarith)
  have hlogq : Real.log q≤L := Real.log_le_log hq hqY
  have hlogx : Real.log x≤2*L := by
    have hEq : x=q*Y := by
      dsimp [Y]
      field_simp [hq.ne']
    calc
      _=Real.log q+Real.log Y := by rw [hEq,Real.log_mul hq.ne' hY.ne']
      _≤_ := by change Real.log q+L≤2*L; linarith
  have hlog2 : Real.log 2≤Real.log x :=
    Real.log_le_log (by norm_num) hx2
  have hL₂L : L₂≤4*L := by
    change Real.log (2*x)≤4*L
    rw [Real.log_mul (by norm_num) hx.ne']
    linarith
  let a : ℝ := Y^(1/8 : ℝ)
  let z : ℕ := ⌊a⌋₊
  let G : ℝ := oddSquarefreeHarmonic z
  let s : ℝ := Real.sqrt Y
  have ha1 : 1≤a := Real.one_le_rpow hY1.le (by norm_num)
  have ha : 0<a := by linarith
  have hz : 1≤z := Nat.floor_pos.mpr ha1
  have hz1 : 1≤(z : ℝ) := by exact_mod_cast hz
  have hza : (z : ℝ)≤a := Nat.floor_le ha.le
  have haz : a<(z : ℝ)+1 := Nat.lt_floor_add_one a
  have hG : 0<G := oddSquarefreeHarmonic_pos z hz
  have hGlog : L/32≤G := by
    have hlogfloor : Real.log a≤Real.log ((z+1 : ℕ) : ℝ) := by
      apply Real.log_le_log ha
      simpa only [Nat.cast_add,Nat.cast_one] using haz.le
    have hloga : Real.log a=L/8 := by
      change Real.log (Y^(1/8 : ℝ))=L/8
      rw [Real.log_rpow hY]
      change (1/8 : ℝ)*L=L/8
      ring
    have hG0 : Real.log ((z+1 : ℕ) : ℝ)/4≤G :=
      native_oddSquarefreeHarmonic_log_lower z
    rw [hloga] at hlogfloor
    linarith
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hss : s^2=Y := Real.sq_sqrt hY.le
  have hz4 : (z : ℝ)^4≤s := by
    calc
      _≤a^4 := by gcongr
      _=s := by
        change (Y^(1/8 : ℝ))^4=Real.sqrt Y
        rw [← Real.rpow_mul_natCast hY.le,Real.sqrt_eq_rpow]
        norm_num
  have hzz4 : (z : ℝ)≤(z : ℝ)^4 := by
    calc
      _=(z : ℝ)^1 := by simp
      _≤_ := pow_le_pow_right₀ hz1 (by decide)
  have hlogY : L≤2*s := by
    have hlogs : L=2*Real.log s := by
      change Real.log Y=2*Real.log s
      rw [← hss,Real.log_pow]
      norm_num
    linarith [Real.log_le_self hs0]
  have hmain : Y*G⁻¹≤32*Y/L := by
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ hG hL).mpr
    have h := mul_le_mul_of_nonneg_left (show L≤32*G by linarith) hY.le
    calc
      _≤Y*(32*G) := h
      _=_ := by ring
  have hsmall : (z : ℝ)+(z : ℝ)^4≤4*Y/L := by
    calc
      _≤2*s := by linarith [hzz4.trans hz4]
      _≤4*Y/L := by
        apply (le_div_iff₀ hL).mpr
        calc
          _≤(2*s)*(2*s) := mul_le_mul_of_nonneg_left hlogY (by positivity)
          _=4*Y := by rw [← hss]; ring
  have hfinite := native_dyadicClassCount_le_square_budget X t r z hr hz
  change (dyadicClassCount X t r : ℝ)≤(z : ℝ)+Y*G⁻¹+(z : ℝ)^4 at hfinite
  change (dyadicClassCount X t r : ℝ)≤144*x/(q*L₂)
  calc
    _≤(z : ℝ)+Y*G⁻¹+(z : ℝ)^4 := hfinite
    _=Y*G⁻¹+((z : ℝ)+(z : ℝ)^4) := by ring
    _≤32*Y/L+4*Y/L := add_le_add hmain hsmall
    _=36*Y/L := by ring
    _≤144*Y/L₂ := by
      apply (div_le_div_iff₀ hL hL₂).mpr
      calc
        _≤(36*Y)*(4*L) := mul_le_mul_of_nonneg_left hL₂L (by positivity)
        _=_ := by ring
    _=_ := by
      dsimp [Y]
      field_simp [hq.ne',hL₂.ne'] <;> ring

end AttackOnCollatz
