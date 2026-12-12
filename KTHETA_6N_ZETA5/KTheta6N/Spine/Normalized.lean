import KTheta6N.Spine.Criterion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The normalized criterion is independent of the determinant. The degree
and strict positivity are needed only at cofinal indices. Each such index
by itself gives an explicit lower bound on every possible denominator.
-/
open Filter Topology
namespace KTheta6N

/-- At one positive evaluation the denominator times the normalized
value is at least one, for any positive degree budget D. -/
theorem denominator_barrier {x : ℝ} (P : Polynomial ℤ) {D : ℕ}
    (hD : 0 < D) (hdeg : P.natDegree ≤ D)
    (hy : 0 < P.eval₂ (Int.castRingHom ℝ) x)
    {a : ℤ} {b : ℕ} (hb : 0 < b) (hx : (b : ℝ) * x = (a : ℝ)) :
    1 ≤ (b : ℝ) * (P.eval₂ (Int.castRingHom ℝ) x) ^ (1 / (D : ℝ)) := by
  obtain ⟨z, hz⟩ := integer_scaled_eval₂ P hdeg a b hx
  have hb' : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hzpos : (0 : ℝ) < (z : ℝ) := by
    rw [← hz]
    exact mul_pos (pow_pos hb' D) hy
  have hone : (1 : ℝ) ≤ (z : ℝ) :=
    Int.cast_one_le_of_pos (Int.cast_pos.mp hzpos)
  rw [one_div]
  by_contra h
  have hlt := pow_lt_one₀
    (mul_nonneg hb'.le (Real.rpow_nonneg hy.le ((D : ℝ)⁻¹))) (lt_of_not_ge h) hD.ne'
  rw [mul_pow, Real.rpow_inv_natCast_pow hy.le hD.ne', hz] at hlt
  exact (not_lt_of_ge hone) hlt

/-- The full normalized limit rules out each denominator separately.
The chosen cofinal set can be arbitrarily sparse. -/
theorem irrational_of_normalized_cofinal {x : ℝ} (P : ℕ → Polynomial ℤ)
    (hhit : ∀ N : ℕ, ∃ n ≥ N, (P n).natDegree ≤ 6*n ∧
      0 < (P n).eval₂ (Int.castRingHom ℝ) x)
    (hlim : Tendsto (fun n : ℕ =>
      ((P n).eval₂ (Int.castRingHom ℝ) x) ^ (1 / (6 * (n : ℝ)))) atTop (𝓝 0)) :
    Irrational x := by
  by_contra h
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  have hd : 0 < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hx : (q.den : ℝ) * x = (q.num : ℝ) := by
    rw [hq, Rat.cast_def, mul_comm, div_mul_cancel₀ _ hd.ne']
  have hc : Tendsto (fun _ : ℕ => (q.den : ℝ)) atTop (𝓝 (q.den : ℝ)) :=
    tendsto_const_nhds
  have hlt := (tendsto_order.1 (hc.mul hlim)).2 1 (by simp)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hlt
  obtain ⟨n, hn, hdeg, hpos⟩ := hhit (N+1)
  have hn' : 0 < 6*n := by omega
  have hbar := denominator_barrier (P n) hn' hdeg hpos q.den_pos hx
  rw [Nat.cast_mul, Nat.cast_ofNat] at hbar
  exact (not_lt_of_ge hbar) (hN n (by omega))

/-- The strict quadratic estimate gives the normalized limit without
any arithmetic premise. -/
theorem normalized_limit_of_quadratic (u : ℕ → ℝ)
    (hu : ∀ᶠ n : ℕ in atTop, 0 < u n ∧ u n < Real.exp (-((n : ℝ)^2))) :
    Tendsto (fun n : ℕ => u n ^ (1 / (6 * (n : ℝ)))) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ)/6))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 6))
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hu] with n hn
    exact Real.rpow_nonneg hn.1.le _
  · filter_upwards [hu, eventually_gt_atTop (0 : ℕ)] with n h hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hl := (Real.log_lt_iff_lt_exp h.1).mpr h.2
    rw [Real.rpow_def_of_pos h.1, Real.exp_le_exp]
    calc
      _ ≤ -((n : ℝ)^2) * (1 / (6 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right hl.le (by positivity)
      _ = -((n : ℝ)/6) := by field_simp <;> ring

end KTheta6N

#print axioms KTheta6N.denominator_barrier
#print axioms KTheta6N.irrational_of_normalized_cofinal
#print axioms KTheta6N.normalized_limit_of_quadratic
