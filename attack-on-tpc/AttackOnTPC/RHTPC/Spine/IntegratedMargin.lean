import AttackOnTPC.RHTPC.Spine.SquareInjection

/-!
The same estimate at n+1 and at floor(sqrt n) supplies the margin.
All constants are fixed. No asymptotic for primes in progressions occurs here.
-/
set_option autoImplicit false
noncomputable section
open Filter

namespace AttackOnTPC.RHTPC

def IntegratedEstimate : Prop :=
  _root_.RiemannHypothesis →
    ∀ᶠ n : ℕ in atTop,
      |integratedPsi n - (n : ℝ)^2 / 2| ≤ (n : ℝ) * Real.sqrt n / 16

private theorem floor_scale {x y : ℝ} (hx : 4096 ≤ x)
    (_hy : 0 ≤ y) (hs : Real.sqrt x < y + 1) :
    x * Real.sqrt x * (27 / 64) ≤ y^3 := by
  have ht : 64 ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (by linarith only [hx])
  have hu : 3 / 4 * Real.sqrt x ≤ y := by linarith only [hs, ht]
  have hl := pow_le_pow_left₀ (by positivity) hu 3
  have he := Real.sq_sqrt (show 0 ≤ x by linarith only [hx])
  have hr : Real.sqrt x ^ 3 = x * Real.sqrt x := by rw [pow_succ, he]
  linarith only [hl, hr]

private theorem shift_cost {x : ℝ} (hx : 4096 ≤ x) :
    (x+1)^2/2 + (x+1)*Real.sqrt (x+1)/16 ≤ x*(x-1)/2 + x*Real.sqrt x/8 := by
  have hx0 : 0 ≤ x := by linarith
  have hr : 64 ≤ Real.sqrt x :=
    Real.le_sqrt_of_sq_le (by linarith only [hx])
  have h1 : x+1 ≤ 6/5*x := by linarith only [hx]
  have h2 : Real.sqrt (x+1) ≤ 6/5*Real.sqrt x := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    rw [mul_pow, Real.sq_sqrt hx0]
    linarith only [hx]
  have h3 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left hr hx0
  linarith only [h3, h4, hx]

theorem discreteMargin_of_integrated (h : IntegratedEstimate) : DiscreteMargin := by
  intro hrh
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h hrh)
  refine ⟨1/64, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (4096 : ℕ), eventually_ge_atTop N,
    eventually_ge_atTop (N^2)] with n hn hnN hn2
  have hx : (4096 : ℝ) ≤ n := by exact_mod_cast hn
  let m := ⌊Real.sqrt (n : ℝ)⌋₊
  have hmN : N ≤ m := Nat.le_floor
    (Real.le_sqrt_of_sq_le (by exact_mod_cast hn2))
  have hm2 : m^2 ≤ n := by
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m)
      (Nat.floor_le (Real.sqrt_nonneg (n : ℝ))) 2
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    exact_mod_cast hsq
  have hm1 : (1 : ℝ) ≤ m := by
    have ht : 64 ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by linarith only [hx])
    have hh : Real.sqrt (n : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [ht, hh]
  have hs : Real.sqrt m ≤ (m : ℝ) := by
    refine (Real.sqrt_le_left (Nat.cast_nonneg _)).mpr ?_
    simpa only [mul_one, sq] using mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg (α := ℝ) m)
  have hf : (m : ℝ)^2 / 3 ≤ integratedPsi m := by
    have hlow := (abs_le.mp (hN m hmN)).1
    linarith only [hlow, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) m),
      sq_nonneg (m : ℝ)]
  have scale := floor_scale hx (Nat.cast_nonneg (α := ℝ) m) (Nat.lt_floor_add_one _)
  have cost := (abs_le.mp (hN (n+1) (by omega))).2
  rw [Nat.cast_add, Nat.cast_one] at cost
  have hmain := discreteSignal_lower n m (by omega) (by omega)
  linarith only [hmain, scale, cost, shift_cost hx,
    mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) m)]

end AttackOnTPC.RHTPC
