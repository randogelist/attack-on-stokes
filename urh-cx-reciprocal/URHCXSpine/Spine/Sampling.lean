import Mathlib

/-!
# Signed fourth-power sums and the continuous Landau input

The two quadrature estimates are analytic data to be established for the
actual Euler rows. The conversion from those estimates and the signed
arithmetic bound to a continuous exponential bound is proved below.
-/

set_option autoImplicit false
noncomputable section

namespace URHCXSpine

open Filter

/-- The arithmetic sum is signed. Cancellation is allowed before bounding. -/
def sampleSum (D : ℝ → ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (m : ℝ)^4 * D ((m : ℝ)^4)

/-- The constant and the cutoff may depend on the pair and the exponent. -/
def SignedBound (D : ℝ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ M : ℕ in atTop, sampleSum D M ≤ C * (M : ℝ) ^ ((7 : ℝ) + δ)

/-- The continuous primitive of the fourth-power integrand. -/
def primitive (D : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..y, t^4 * D (t^4)

/-- If V(x) = x^(-5/4) I(x^(1/4)), this is exp(-v) V(exp v). -/
def laplaceInput (D : ℝ → ℝ) (v : ℝ) : ℝ :=
  Real.exp (-(9/4 : ℝ) * v) * primitive D (Real.exp (v/4))

/-- The analytic quadrature obligations are independent of SignedBound.
A bound on the variation of the right derivative of t^4 D(t^4) controls
the accumulated midpoint error. A Lipschitz bound for the integrand
controls the chord error on each interval of length one. -/
structure Quadrature (D : ℝ → ℝ) : Prop where
  midpoint : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧
    ∀ᶠ n : ℕ in atTop,
      |primitive D ((n : ℝ) + 1/2) - sampleSum D n| ≤
        A * (n : ℝ) ^ ((7 : ℝ) + δ)
  chord : ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |primitive D ((n : ℝ) + 1/2 + t) -
        ((1 - t) * primitive D ((n : ℝ) + 1/2) +
           t * primitive D (((n + 1 : ℕ) : ℝ) + 1/2))| ≤
        B * (n : ℝ) ^ ((7 : ℝ) + δ)

private theorem affine_upper {x y t b : ℝ}
    (hx : x ≤ b) (hy : y ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - t) * x + t * y ≤ b := by
  calc
    _ ≤ (1 - t) * b + t * b :=
      add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'))
        (mul_le_mul_of_nonneg_left hy ht)
    _ = b := by ring

/-- Interpolate the one-sided upper bounds between consecutive
half-integers. No lower bound on the signed samples is used. -/
theorem primitive_bound {D : ℝ → ℝ} (q : Quadrature D) (a : SignedBound D)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ y : ℝ in atTop, primitive D y ≤ K * y ^ ((7 : ℝ) + δ) := by
  obtain ⟨C, hC, hS⟩ := a δ hδ
  obtain ⟨A, hA, hM⟩ := q.midpoint δ hδ
  obtain ⟨B, hB, hL⟩ := q.chord δ hδ
  let r : ℝ := 7 + δ
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have endpoint : ∀ᶠ n : ℕ in atTop,
      primitive D ((n : ℝ) + 1/2) ≤ (C + A) * (n : ℝ) ^ r := by
    filter_upwards [hS, hM] with n hs hm
    dsimp [r]
    rw [add_mul]
    linarith only [hs, (abs_le.mp hm).2]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (endpoint.and hL)
  refine ⟨(C + A + B) * (2 : ℝ) ^ r, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with y hy
  have hN0 : 0 ≤ (N : ℝ) := by positivity
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 ≤ y := by linarith
  let n : ℕ := ⌊y - 1/2⌋₊
  have hn : N ≤ n := Nat.le_floor (by linarith : (N : ℝ) ≤ y - 1/2)
  have left : (n : ℝ) ≤ y - 1/2 := Nat.floor_le (by linarith : 0 ≤ y - 1/2)
  have right : y - 1/2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  let t : ℝ := y - ((n : ℝ) + 1/2)
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht' : t ≤ 1 := by dsimp [t]; linarith
  have pn : (n : ℝ) ^ r ≤ (2*y) ^ r :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) hr
  have ps : ((n + 1 : ℕ) : ℝ) ^ r ≤ (2*y) ^ r :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by push_cast; linarith) hr
  have ca : 0 ≤ C + A := by positivity
  have u := (hN n hn).1.trans (mul_le_mul_of_nonneg_left pn ca)
  have v := (hN (n + 1) (hn.trans (Nat.le_succ n))).1.trans
    (mul_le_mul_of_nonneg_left ps ca)
  have chordUpper := affine_upper u v ht ht'
  have err := (abs_le.mp ((hN n hn).2 t ht ht')).2.trans
    (mul_le_mul_of_nonneg_left pn hB.le)
  rw [show (n : ℝ) + 1/2 + t = y by dsimp [t]; ring] at err
  calc
    primitive D y ≤ (C + A) * (2*y) ^ r + B * (2*y) ^ r := by
      linarith only [chordUpper, err]
    _ = (C + A + B) * (2 : ℝ) ^ r * y ^ r := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hy0]
      ring

/-- With δ = 2β - 1 the exponent is β - 1 - δ/4 before absorbing K.
The spare positive exponent absorbs the entire constant. -/
theorem laplace_bound {D : ℝ → ℝ} (q : Quadrature D) (a : SignedBound D)
    {β : ℝ} (hb : 1/2 < β) :
    ∀ᶠ v : ℝ in atTop, laplaceInput D v ≤ Real.exp ((β - 1) * v) := by
  let δ : ℝ := 2*β - 1
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd4 : 0 < δ/4 := by positivity
  obtain ⟨K, _, h⟩ := primitive_bound q a hd
  obtain ⟨Y, hY⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (4*Y),
    eventually_ge_atTop (K / (δ/4))] with v hv hkv
  have ylarge : Y ≤ Real.exp (v/4) := by
    linarith [Real.add_one_le_exp (v/4)]
  have ksmall : K ≤ Real.exp ((δ/4) * v) := by
    have hkv' := (div_le_iff₀ hd4).mp hkv
    rw [mul_comm v (δ/4)] at hkv'
    exact hkv'.trans (by linarith [Real.add_one_le_exp ((δ/4) * v)])
  calc
    laplaceInput D v ≤ Real.exp (-(9/4 : ℝ) * v) *
        (K * (Real.exp (v/4)) ^ ((7 : ℝ) + δ)) :=
      mul_le_mul_of_nonneg_left (hY _ ylarge) (Real.exp_pos _).le
    _ ≤ Real.exp (-(9/4 : ℝ) * v) *
        (Real.exp ((δ/4) * v) * (Real.exp (v/4)) ^ ((7 : ℝ) + δ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ksmall (by positivity)) (Real.exp_pos _).le
    _ = Real.exp ((β - 1) * v) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [δ]
      ring

end URHCXSpine

end
