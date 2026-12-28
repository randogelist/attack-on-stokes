import GL2FixedGap.main

/-!
BX07. Local recovery from the divisor identity of the twisted functional equation.
The input to this module is the comparison *after* twisting away the auxiliary
places. The construction of the character, the functional equation, and the
finite exceptional heights of the archimedean factors are arithmetic inputs.
-/

set_option autoImplicit false
noncomputable section

namespace GL2RankinSelbergProducts.Forward
open scoped Classical

/-- The row index starts at zero, so the first entry is the ordinary trace. -/
def powerTrace (A : Multiset ℂ) (n : ℕ) : ℂ :=
  (A.map (fun x => x ^ (n + 1))).sum

/-- We discard zero parameters since they contribute the constant Euler factor 1. -/
def SmallRoots (q : ℝ) (A : Multiset ℂ) : Prop :=
  ∀ x ∈ A, x ≠ 0 ∧ ‖x‖ ^ 2 < q

/-- The parameter whose twisted linear Euler denominator vanishes at z. -/
def reciprocal (q : ℝ) (c z : ℂ) : ℂ :=
  Complex.exp (z * (Real.log q : ℂ)) / c

/-- Local orders in (11), cross-multiplied to stay in natural numbers.
Bad heights can cover both sets of gamma factors. The two dual multisets
need not be identified with the direct multisets. -/
structure DivisorComparison (A B : Multiset ℂ) where
  q : ℝ
  hq : 1 < q
  phase : ℂ
  phase_unit : ‖phase‖ = 1
  dualA : Multiset ℂ
  dualB : Multiset ℂ
  directA : SmallRoots q A
  directB : SmallRoots q B
  reflectedA : SmallRoots q dualA
  reflectedB : SmallRoots q dualB
  bad : Finset ℝ
  fe : ∀ z : ℂ, z.im ∉ bad →
    Multiset.count (reciprocal q phase z) A +
        Multiset.count (reciprocal q phase⁻¹ (1 - z)) dualB =
    Multiset.count (reciprocal q phase z) B +
        Multiset.count (reciprocal q phase⁻¹ (1 - z)) dualA

private theorem avoid_heights (bad : Finset ℝ) (x : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ n : ℕ, x + (n : ℝ) * d ∉ bad := by
  obtain ⟨B, hB⟩ := bad.finite_toSet.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - x) / d)
  have he := (div_lt_iff₀ hd).mp hn
  refine ⟨n, ?_⟩
  intro hi
  have hh : x + (n : ℝ) * d ≤ B := hB hi
  linarith

/-- Pull a nonzero parameter back to a height away from all gamma divisors
by moving by a natural multiple of the true imaginary period 2π / log q. -/
theorem reciprocal_away {q : ℝ} (hq : 1 < q) {c x : ℂ} (hc : c ≠ 0) (hx : x ≠ 0)
    (bad : Finset ℝ) : ∃ z : ℂ, z.im ∉ bad ∧ reciprocal q c z = x := by
  let L : ℝ := Real.log q
  have hL : 0 < L := Real.log_pos hq
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  let d : ℝ := 2 * Real.pi / L
  have hd : 0 < d := div_pos (mul_pos (by norm_num) Real.pi_pos) hL
  let z₀ : ℂ := Complex.log (c * x) / (L : ℂ)
  obtain ⟨n, hn⟩ := avoid_heights bad z₀.im hd
  let t : ℝ := (n : ℝ) * d
  refine ⟨z₀ + (t : ℂ) * Complex.I, ?_, ?_⟩
  · simpa only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, t] using hn
  · have hstep : (t : ℂ) * (L : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ)) := by
      have hr : t * L = (n : ℝ) * (2 * Real.pi) := by
        dsimp only [t, d]
        rw [mul_assoc, div_mul_cancel₀ _ hL.ne']
      simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat] using
        congrArg Complex.ofReal hr
    have hbase : z₀ * (L : ℂ) = Complex.log (c * x) := div_mul_cancel₀ _ hLc
    have hs : (z₀ + (t : ℂ) * Complex.I) * (L : ℂ) =
        Complex.log (c * x) + (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [add_mul, hbase, mul_right_comm (t : ℂ) Complex.I (L : ℂ), hstep]
      ring
    change Complex.exp ((z₀ + (t : ℂ) * Complex.I) * (L : ℂ)) / c = x
    rw [hs, Complex.exp_add, Complex.exp_log (mul_ne_zero hc hx), Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I, one_pow, mul_one]
    exact (div_eq_iff hc).mpr (mul_comm c x)

/-- Inverting the twist at the reflected point makes the phase cancel. -/
theorem reciprocal_product {q : ℝ} (hq : 1 < q) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    reciprocal q c z * reciprocal q c⁻¹ (1 - z) = (q : ℂ) := by
  unfold reciprocal
  rw [div_mul_div_comm, mul_inv_cancel₀ hc, div_one, ← Complex.exp_add,
    show z * (Real.log q : ℂ) + (1 - z) * (Real.log q : ℂ) = (Real.log q : ℂ) by ring,
    ← Complex.ofReal_exp, Real.exp_log (zero_lt_one.trans hq)]

/-- The direct and reflected supports cannot meet. This is the strict
half-plane separation in multiplicative coordinates. -/
private theorem outside_reflected {q : ℝ} {x y : ℂ} (hx : ‖x‖ ^ 2 < q)
    (hxy : ‖x‖ * ‖y‖ = q) {M : Multiset ℂ} (hM : SmallRoots q M) : y ∉ M := by
  intro hm
  have hy := (hM y hm).2
  nlinarith only [hx, hy, hxy, sq_nonneg (‖x‖ - ‖y‖)]

/-- Equality of local parameters including multiplicity, before taking traces. -/
theorem DivisorComparison.same {A B : Multiset ℂ} (C : DivisorComparison A B) : A = B := by
  have hc : C.phase ≠ 0 := by
    intro he
    have hu := C.phase_unit
    rw [he, norm_zero] at hu
    exact zero_ne_one hu
  apply Multiset.ext.mpr
  intro x
  by_cases hm : x ∈ A ∨ x ∈ B
  · have hx : x ≠ 0 ∧ ‖x‖ ^ 2 < C.q := hm.elim (C.directA x) (C.directB x)
    obtain ⟨z, hz, he⟩ := reciprocal_away C.hq hc hx.1 C.bad
    have hn : ‖x‖ * ‖reciprocal C.q C.phase⁻¹ (1 - z)‖ = C.q := by
      rw [← he, ← norm_mul, reciprocal_product C.hq hc, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans C.hq)]
    have hf := C.fe z hz
    rw [he, Multiset.count_eq_zero.mpr (outside_reflected hx.2 hn C.reflectedB),
      Multiset.count_eq_zero.mpr (outside_reflected hx.2 hn C.reflectedA)] at hf
    simpa only [add_zero] using hf
  · have hA : x ∉ A := fun h => hm (Or.inl h)
    have hB : x ∉ B := fun h => hm (Or.inr h)
    rw [Multiset.count_eq_zero.mpr hA, Multiset.count_eq_zero.mpr hB]

end GL2RankinSelbergProducts.Forward
end
