import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskEulerMaclaurin

/-!
# Elementary derivatives in the Euler–Maclaurin approximant

These are raw derivatives at the translated origin. The Taylor coefficient
normalization by n! is applied separately.
-/

noncomputable section
namespace BKQ
open Filter
open scoped Topology

theorem emPower_deriv (a : ℂ) (k n : ℕ) :
    iteratedDeriv n (fun z => emPower k (a + z)) 0 =
      (-(Real.log k : ℂ)) ^ n * emPower k a := by
  have he : emPower k = fun z : ℂ => Complex.exp (-(Real.log k : ℂ) * z) := by
    funext z
    unfold emPower
    congr 1
    ring
  rw [iteratedDeriv_comp_const_add n (emPower k) a]
  change iteratedDeriv n (emPower k) (a + 0) = _
  rw [add_zero, he, iteratedDeriv_cexp_const_mul]

/-- On a neighborhood avoiding zero, the induction hypothesis supplies
the quotient whose derivative gives the next order. -/
private theorem emPole_unshifted (n : ℕ) {x : ℂ} (hx : x ≠ 0) :
    iteratedDeriv n (fun z : ℂ => 16 / z) x =
      16 * (-1 : ℂ) ^ n * (n.factorial : ℂ) / x ^ (n + 1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let c : ℂ := 16 * (-1 : ℂ) ^ n * (n.factorial : ℂ)
    have hloc : iteratedDeriv n (fun z : ℂ => 16 / z) =ᶠ[𝓝 x]
        (fun z : ℂ => c / z ^ (n + 1)) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact ih (x := y) hy
    have hd := (hasDerivAt_const (x := x) (c := c)).fun_div
      (hasDerivAt_pow (n + 1) x) (pow_ne_zero (n + 1) hx)
    rw [iteratedDeriv_succ, hloc.deriv_eq, hd.deriv]
    apply (div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hx)) (pow_ne_zero _ hx)).mpr
    simp only [c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel,
      pow_succ]
    ring

theorem emPole_deriv (a : ℂ) (ha : a ≠ 1) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ => 16 / (a + z - 1)) 0 =
      16 * (-1 : ℂ) ^ n * (n.factorial : ℂ) / (a - 1) ^ (n + 1) := by
  calc
    _ = iteratedDeriv n (fun t : ℂ => 16 / (t - 1)) (a + 0) :=
      congrFun (iteratedDeriv_comp_const_add n (fun t : ℂ => 16 / (t - 1)) a) 0
    _ = iteratedDeriv n (fun t : ℂ => 16 / t) (a - 1) := by
      rw [add_zero]
      exact congrFun (iteratedDeriv_comp_sub_const n (fun t : ℂ => 16 / t) 1) a
    _ = _ := emPole_unshifted n (sub_ne_zero.mpr ha)

end BKQ
end
