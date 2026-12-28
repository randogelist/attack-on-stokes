import SO3Transfer.Twist.Frontend
import SO3Transfer.Twist.Spine.Radicals

/-!
Write r = 1/2 + s. The two powers have product p. If their sum is
algebraic, each is algebraic. For rational r they can even be recovered
in the field of the sum, using the common quadratic recurrence.
-/
namespace SO3Transfer.Twist
set_option autoImplicit false
noncomputable section

private theorem half_sum_mem (K : IntermediateField ℚ ℂ) {x y : ℂ}
    (hs : x + y ∈ K) (hd : x - y ∈ K) : x ∈ K := by
  have two : (2 : ℂ) ∈ K := by
    simpa using K.natCast_mem 2
  have hm := K.div_mem (K.add_mem hs hd) two
  rw [show (x + y + (x - y)) / 2 = x by ring] at hm
  exact hm

/-- The discriminant equals the square of the difference of the roots. -/
theorem algebraic_first (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    {p : ℕ} (hp : p.Prime) {r : ℂ} (h : weight p r ∈ K) :
    IsAlgebraic ℚ ((p : ℂ) ^ r) := by
  let L := algebraicClosure ℚ ℂ
  let x := (p : ℂ) ^ r
  let y := (p : ℂ) ^ (1 - r)
  have hs : x + y ∈ L := le_algebraicClosure ℚ ℂ K h
  have hm : x * y ∈ L := by
    rw [show x * y = (p : ℂ) from weight_product hp r]
    exact L.natCast_mem p
  have hd : (x - y) ^ 2 ∈ L := by
    have hu := L.add_mem hm hm
    rw [show (x - y) ^ 2 = (x + y) * (x + y) - (x * y + x * y + (x * y + x * y)) by ring]
    exact L.sub_mem (L.mul_mem hs hs) (L.add_mem hu hu)
  have ha : IsAlgebraic ℚ (x - y) :=
    IsAlgebraic.of_pow (n := 2) (by decide) (mem_algebraicClosure_iff.mp hd)
  exact mem_algebraicClosure_iff.mp (half_sum_mem L hs (mem_algebraicClosure_iff.mpr ha))

private theorem power_injective_real {p n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (u v : ℝ) (h : ((p : ℂ) ^ (u : ℂ)) ^ n = ((p : ℂ) ^ (v : ℂ)) ^ n) :
    u = v := by
  have hpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hgt : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [← Complex.ofReal_natCast p, ← Complex.ofReal_cpow hpos.le u,
    ← Complex.ofReal_cpow hpos.le v, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.ofReal_inj, ← Real.rpow_mul_natCast hpos.le,
    ← Real.rpow_mul_natCast hpos.le, Real.rpow_right_inj hpos hgt.ne'] at h
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h

theorem clear_denominator (p : ℕ) (r : ℚ) :
    ((p : ℂ) ^ (r : ℂ)) ^ r.den = (p : ℂ) ^ r.num := by
  have hd : (r.den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  rw [← Complex.cpow_mul_nat, Rat.cast_def, div_mul_cancel₀ _ hd, Complex.cpow_intCast]

/-- Recover the first power even if the two roots coincide. -/
theorem rational_first_mem (K : IntermediateField ℚ ℂ) {p : ℕ} (hp : p.Prime)
    (r : ℚ) (h : weight p (r : ℂ) ∈ K) : (p : ℂ) ^ (r : ℂ) ∈ K := by
  let x := (p : ℂ) ^ (r : ℂ)
  let y := (p : ℂ) ^ (1 - (r : ℂ))
  have hs : x + y ∈ K := h
  have hm : x * y ∈ K := by
    rw [show x * y = (p : ℂ) from weight_product hp (r : ℂ)]
    exact K.natCast_mem p
  have hx : x ^ r.den ∈ K := by
    rw [show x ^ r.den = (p : ℂ) ^ r.num from clear_denominator p r]
    exact K.pow_mem (K.natCast_mem p) r.num
  by_cases he : x ^ r.den = y ^ r.den
  · have eq : (r : ℝ) = 1 - (r : ℝ) := by
      apply power_injective_real hp r.den_pos
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ratCast]
      exact he
    have e : (r : ℂ) = 1 - (r : ℂ) := by
      simpa only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ratCast] using
        congrArg Complex.ofReal eq
    have hxy : x = y := congrArg (fun z : ℂ => (p : ℂ) ^ z) e
    apply half_sum_mem K hs
    rw [hxy, sub_self]
    exact K.zero_mem
  · exact mem_of_sum_and_powers K r.den hs hm hx he

theorem integral_of_weights (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (r : ℚ) (hi : {p : ℕ | p.Prime ∧ weight p (r : ℂ) ∈ K}.Infinite) :
    ∃ k : ℤ, (r : ℂ) = (k : ℂ) := by
  have hd : (r.den : ℤ) ∣ r.num := by
    by_contra hn
    apply hi
    apply (finite_prime_power_roots K r.den r.den_pos r.num hn).subset
    rintro p ⟨hp, hm⟩
    exact ⟨hp, (p : ℂ) ^ (r : ℂ), rational_first_mem K hp r hm, clear_denominator p r⟩
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  rw [Rat.cast_def, hk, Int.cast_mul, Int.cast_natCast,
    div_eq_iff (show (r.den : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr r.den_ne_zero), mul_comm]

/-- If an integer exponent falls outside {0,1}, one term is at least p². -/
theorem integral_weight_bound {p : ℕ} (hp : p.Prime) (k : ℤ)
    (h : ‖weight p (k : ℂ)‖ ≤ (p : ℝ) + 1) : k = 0 ∨ k = 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : (0 : ℝ) < p := by linarith
  have hreal : weight p (k : ℂ) =
      (((p : ℝ) ^ (k : ℝ) + (p : ℝ) ^ (1 - (k : ℝ)) : ℝ) : ℂ) := by
    rw [weight, Complex.ofReal_add, Complex.ofReal_cpow hpos.le,
      Complex.ofReal_cpow hpos.le, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_intCast]
  have ha := Real.rpow_pos_of_pos hpos (k : ℝ)
  have hb := Real.rpow_pos_of_pos hpos (1 - (k : ℝ))
  rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (add_pos ha hb)] at h
  have big (u : ℝ) (hu : 2 ≤ u) : (p : ℝ) + 1 < (p : ℝ) ^ u := by
    have hs : (p : ℝ) + 1 < (p : ℝ) ^ (2 : ℕ) := by nlinarith
    rw [← Real.rpow_natCast] at hs
    exact hs.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa using hu))
  by_cases hk : k ≥ 2
  · have hl := big k (by exact_mod_cast hk)
    exfalso
    linarith
  by_cases hk' : k ≤ -1
  · have hl : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
    have hh := big (1 - (k : ℝ)) (by linarith)
    exfalso
    linarith
  omega

end
end SO3Transfer.Twist
