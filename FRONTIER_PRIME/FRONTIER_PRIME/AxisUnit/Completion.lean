import FRONTIER_PRIME.AxisUnit.Defs

/-! Logarithmic derivative of the completed function at the positive even integers. -/

namespace FrontierPrime.AU
set_option autoImplicit false

noncomputable def completed (r c : ℕ) (δ : ℝ) (Z : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * (z - 1) * Complex.exp (z * ((δ : ℂ) / 2 - (r : ℂ) / 2 * (Real.log Real.pi : ℂ) -
    (c : ℂ) * (Real.log (2 * Real.pi) : ℂ))) *
    (Complex.Gamma (z / 2)) ^ r * (Complex.Gamma z) ^ c * Z z

private structure AxisLog (x : ℂ) (f : ℂ → ℂ) (u : ℂ) : Prop where
  diff : DifferentiableAt ℂ f x
  ne : f x ≠ 0
  value : logDeriv f x = u

private theorem AxisLog.mul {x u v : ℂ} {f g : ℂ → ℂ}
    (hf : AxisLog x f u) (hg : AxisLog x g v) :
    AxisLog x (fun z => f z * g z) (u + v) := by
  refine ⟨hf.diff.mul hg.diff, mul_ne_zero hf.ne hg.ne, ?_⟩
  rw [logDeriv_mul x hf.ne hg.ne hf.diff hg.diff, hf.value, hg.value]

private theorem AxisLog.pow {x u : ℂ} {f : ℂ → ℂ} (hf : AxisLog x f u) (k : ℕ) :
    AxisLog x (fun z => f z ^ k) ((k : ℂ) * u) := by
  refine ⟨hf.diff.pow k, pow_ne_zero k hf.ne, ?_⟩
  rw [logDeriv_fun_pow hf.diff k, hf.value]

private theorem gamma_axis {n : ℕ} (hn : 1 ≤ n) :
    AxisLog (n : ℂ) Complex.Gamma
      ((harmonic (n - 1) : ℂ) - (Real.eulerMascheroniConstant : ℂ)) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.cast_succ, Nat.succ_sub_one]
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    refine ⟨Complex.differentiableAt_Gamma_nat_add_one n, ?_, ?_⟩
    · rw [Complex.Gamma_nat_eq_factorial]
      exact hf
    · rw [logDeriv_apply, Complex.deriv_Gamma_nat, Complex.Gamma_nat_eq_factorial,
        div_eq_iff hf]
      try push_cast
      ring

private theorem gamma_half_axis {x u : ℂ} (h : AxisLog (x / 2) Complex.Gamma u) :
    AxisLog x (fun z => Complex.Gamma (z / 2)) (u * (1 / 2)) := by
  have hd := (hasDerivAt_id' x).div_const (2 : ℂ)
  refine ⟨h.diff.comp x hd.differentiableAt, h.ne, ?_⟩
  exact (logDeriv_comp (g := fun z : ℂ => z / 2) h.diff hd.differentiableAt).trans
    (congrArg₂ (· * ·) h.value hd.deriv)

private theorem exponential_axis (x a : ℂ) :
    AxisLog x (fun z => Complex.exp (z * a)) a := by
  have ha : HasDerivAt (fun z : ℂ => z * a) a x := hasDerivAt_mul_const a
  refine ⟨ha.cexp.differentiableAt, Complex.exp_ne_zero _, ?_⟩
  rw [logDeriv_apply, ha.cexp.deriv, div_eq_iff (Complex.exp_ne_zero _), mul_comm]

theorem completion_at {j r c : ℕ} (hj : 1 ≤ j) (δ : ℝ) (Z : ℂ → ℂ)
    (hd : DifferentiableAt ℂ Z (2 * (j : ℂ))) (hne : Z (2 * (j : ℂ)) ≠ 0) :
    completed r c δ Z (2 * (j : ℂ)) ≠ 0 ∧
    (logDeriv (completed r c δ Z) (2 * (j : ℂ))).re =
      UC.axis r c j δ + (logDeriv Z (2 * (j : ℂ))).re := by
  let x := 2 * (j : ℂ)
  let a := (δ : ℂ) / 2 - (r : ℂ) / 2 * (Real.log Real.pi : ℂ) -
    (c : ℂ) * (Real.log (2 * Real.pi) : ℂ)
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hx : 2 ≤ x.re := by
    have hr : x.re = 2 * (j : ℝ) := by simp [x, Complex.mul_re]
    linarith
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hx
    norm_num at hx
  have hx1 : x - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    rw [h, Complex.one_re] at hx
    norm_num at hx
  have hi : AxisLog x (fun z => z) (1 / x) :=
    ⟨differentiableAt_id, hx0, logDeriv_id' x⟩
  have hs : AxisLog x (fun z => z - 1) (1 / (x - 1)) := by
    have h := (hasDerivAt_id' x).sub_const (1 : ℂ)
    refine ⟨h.differentiableAt, hx1, ?_⟩
    rw [logDeriv_apply, h.deriv]
  have hg := gamma_axis (n := 2 * j) (by omega)
  rw [show ((2 * j : ℕ) : ℂ) = x by simp [x]] at hg
  have hh := gamma_axis hj
  rw [show (j : ℂ) = x / 2 by dsimp [x]; ring] at hh
  have hz : AxisLog x Z (logDeriv Z x) := ⟨hd, hne, rfl⟩
  have hp := ((hi.mul hs).mul (exponential_axis x a)).mul ((gamma_half_axis hh).pow r)
  have hall := (hp.mul (hg.pow c)).mul hz
  refine ⟨hall.ne, ?_⟩
  have he : logDeriv (completed r c δ Z) x = (UC.axis r c j δ : ℂ) + logDeriv Z x := by
    refine hall.value.trans ?_
    dsimp only [UC.axis, a, x]
    push_cast
    ring
  change (logDeriv (completed r c δ Z) x).re = UC.axis r c j δ + (logDeriv Z x).re
  rw [he, Complex.add_re, Complex.ofReal_re]

end FrontierPrime.AU
