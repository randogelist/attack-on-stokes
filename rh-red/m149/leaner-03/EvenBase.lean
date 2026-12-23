import M149.ZeroFormula
import RHRedWeakPNT.M40.Moments

/-!
Reduction of the explicit grid estimate to continuous even moments.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace M149.Anchored
open Real GPArithmetic.M40.RR

def compact (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  let x := √t
  x^3 * f x⁻¹

/-- After t = x² the ordinary moments use only the samples at 2n+4. -/
theorem recover {f g : ℝ → ℝ}
    (hf : ContinuousOn (compact f) (Set.Icc 0 1))
    (hg : ContinuousOn (compact g) (Set.Icc 0 1))
    (he : ∀ n : ℕ, moment (compact f) n = moment (compact g) n)
    {y : ℝ} (hy : 1 ≤ y) : f y = g y := by
  have yp : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have xi : 0 < y⁻¹ := inv_pos.mpr yp
  have x1 : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy
  have hx : y⁻¹ ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ xi.le x1⟩
  have eq := moment_unique hf hg he hx
  simp only [compact, Real.sqrt_sq xi.le, inv_inv] at eq
  exact mul_left_cancel₀ (pow_ne_zero 3 xi.ne') eq

def correction (J u v : ℝ) (D : ℝ → ℝ) (y : ℝ) :=
  y * log y + (J/2 - 7/2) * (y-1) - 1/2 + D y + u*y - v

/-- Only a pointwise kernel bound and the scalar anchor estimates enter here. -/
theorem correction_bound {d L J u v y : ℝ} {D : ℝ → ℝ}
    (hd : 1 ≤ d) (hl : 0 ≤ L) (hy : 8 ≤ y)
    (hj : 0 ≤ J) (hJ : J ≤ 3+d*L)
    (hv : 0 ≤ v) (hv' : 2*v ≤ J) (hu : 0 ≤ u) (hu' : u ≤ 3*v)
    (lo : -(d * (y-1) * log y) ≤ D y) (hi : D y ≤ d*y) :
    |correction J u v D y| ≤ d * (y * (7+3*L+log y)) := by
  have h0 : 0 ≤ y := by linarith
  have h1 : 0 ≤ y - 1 := by linarith
  have hd0 : 0 ≤ d := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ y by linarith)
  have dy := mul_le_mul_of_nonneg_right hd h0
  have dl := mul_nonneg hd0 hl
  have dly := mul_nonneg dl h0
  have H := mul_le_mul_of_nonneg_right hJ h0
  have huY := mul_le_mul_of_nonneg_right hu' h0
  have hvY := mul_le_mul_of_nonneg_right hv' h0
  rw [correction, abs_le]
  constructor
  · linarith only [lo, mul_nonneg hj h1, mul_nonneg hu h0, mul_nonneg h0 hlog,
      mul_nonneg hd0 hlog, dy, hy, hv', hJ, dl, mul_nonneg dl h1, dly]
  · linarith only [hi, hj, hv, huY, hvY, H, dy, dly, hy,
      mul_le_mul_of_nonneg_right dy hlog]

/-- The arithmetic and spectral profiles have distinct definitions in the paper. -/
def arithmetic (q : ℕ) (J u v : ℝ) (D : ℝ → ℝ) (y : ℝ) :=
  y^2/2 + correction J u v D y - primitiveTotal q y

structure Data (q : ℕ) where
  J : ℝ
  u : ℝ
  v : ℝ
  D : ℝ → ℝ
  Z : ℝ → ℝ
  anchor : 0 ≤ J ∧ J ≤ 3 + q.totient * log q
  atTwo : 0 ≤ v ∧ 2*v ≤ J ∧ 2*v ≤ q.totient * zeroCost q
  atOne : 0 ≤ u ∧ u ≤ 3*v
  kernel : ∀ y : ℝ, 8 ≤ y →
    -(q.totient * (y-1) * log y : ℝ) ≤ D y ∧ D y ≤ q.totient*y
  spectral : ∀ y : ℝ, 8 ≤ y → |Z y| ≤ mass y * (2*v)
  leftCont : ContinuousOn (compact (arithmetic q J u v D)) (Set.Icc 0 1)
  rightCont : ContinuousOn (compact Z) (Set.Icc 0 1)
  agree : ∀ n : ℕ, moment (compact (arithmetic q J u v D)) n = moment (compact Z) n

def Supply : Prop := ∀ q : ℕ, 2 ≤ q → Nonempty (Data q)

theorem grid (supply : Supply) : GridFormula := by
  intro q t hq y hy
  obtain ⟨a⟩ := supply q hq
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have hd : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (by omega))
  have hl := Real.log_nonneg (show 1 ≤ (q : ℝ) by exact_mod_cast (show 1 ≤ q by omega))
  have hy0 : 0 < y := by linarith
  have he : arithmetic q a.J a.u a.v a.D y = a.Z y :=
    recover a.leftCont a.rightCont a.agree (by linarith)
  unfold arithmetic at he
  have hD := a.kernel y hy
  have hr := correction_bound hd hl hy a.anchor.1 a.anchor.2
    a.atTwo.1 a.atTwo.2.1 a.atOne.1 a.atOne.2 hD.1 hD.2
  have hm : 0 ≤ mass y := by unfold mass; positivity
  have hz := (a.spectral y hy).trans (mul_le_mul_of_nonneg_left a.atTwo.2.2 hm)
  have hp := level_projection q t hq
  have hi := imprimitive_bound q hq hy
  have hdiv : (q.totient : ℝ) * (y ^ 2 / (2 * q.totient : ℝ)) = y ^ 2 / 2 := by
    rw [← div_div, mul_div_cancel₀ _ hφ.ne']
  have hs : 0 < √y := by positivity
  have unused : 0 ≤ (q.totient : ℝ) * (√y * (26 + log q)) := by positivity
  have err : mass y * explicitError q y =
      y * (7 + 3 * log q + log y) + y * (log q / log 2) * log y + √y * (26 + log q) := by
    unfold mass explicitError
    rw [mul_add, mul_assoc y (√y), mul_div_cancel₀ _ hs.ne',
      mul_comm y (√y), mul_assoc (√y) y, mul_div_cancel₀ _ hy0.ne']
    ring
  rw [mul_add, err, abs_le]
  rw [abs_le] at hz hr hi
  constructor <;> apply le_of_mul_le_mul_left _ hφ <;>
    linarith only [he, hp, hdiv, hz.1, hz.2, hr.1, hr.2, hi.1, hi.2, unused]

#print axioms recover
#print axioms grid
end M149.Anchored
end
