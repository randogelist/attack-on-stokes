import FRONTIER_PRIME.AxisUnit.PrimeDefs

/-! Each local Euler term is the geometric sum of the scaled moments
over positive powers of the prime ideal norm. -/

namespace FrontierPrime.AU
set_option autoImplicit false

noncomputable def primeSample (m n j : ℕ) (p : ℕ × ℕ) : ℝ :=
  weight m n p.1 * (((normPower m n p : ℕ) : ℝ) ^ (2 * j))⁻¹

theorem sample_prime_pos {m n j q : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hj : 1 ≤ j)
    (hq : q.Prime) :
    0 < UC.inertiaDegree m n q ∧ 0 < (q : ℝ) ^ (UC.inertiaDegree m n q * (2 * j)) - 1 := by
  have hf := (UC.local_facts hm hn hq).1
  have he : 0 < UC.inertiaDegree m n q * (2 * j) :=
    Nat.mul_pos hf (Nat.mul_pos (by decide) hj)
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  exact ⟨hf, sub_pos.mpr (one_lt_pow₀ hq' he.ne')⟩

private theorem sample_geometric {x : ℝ} (hx : 1 < x) (A : ℝ) :
    HasSum (fun l : ℕ => A * (x ^ (l + 1))⁻¹) (A / (x - 1)) := by
  have hx0 : 0 < x := by linarith
  have hi : x⁻¹ < 1 := by
    rw [← one_div]
    exact (div_lt_iff₀ hx0).mpr (by linarith)
  have hterm : (fun l : ℕ => A * (x ^ (l + 1))⁻¹) =
      fun l : ℕ => A * (x⁻¹ * (x⁻¹) ^ l) := by
    funext l
    rw [← inv_pow x (l + 1), pow_succ']
  have hval : x⁻¹ * (1 - x⁻¹)⁻¹ = (x - 1)⁻¹ := by
    rw [← mul_inv_rev, sub_mul, one_mul, inv_mul_cancel₀ hx0.ne']
  rw [hterm, div_eq_mul_inv, ← hval]
  exact ((hasSum_geometric_of_lt_one (inv_pos.mpr hx0).le hi).mul_left x⁻¹).mul_left A

private theorem sample_local {m n j : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hj : 1 ≤ j)
    (q : ℕ) : HasSum (fun l : ℕ => primeSample m n j (q, l)) (UC.eulerTerm m n j q) := by
  by_cases hq : q.Prime
  · let f := UC.inertiaDegree m n q
    have hx : 1 < (q : ℝ) ^ (2 * j * f) := by
      rw [Nat.mul_comm (2 * j) f]
      exact sub_pos.mp (sample_prime_pos hm hn hj hq).2
    have hterm : (fun l : ℕ => primeSample m n j (q, l)) =
        fun l : ℕ => weight m n q * (((q : ℝ) ^ (2 * j * f)) ^ (l + 1))⁻¹ := by
      funext l
      change weight m n q * (((q ^ (f * (l + 1)) : ℕ) : ℝ) ^ (2 * j))⁻¹ = _
      rw [Nat.cast_pow, ← pow_mul, ← pow_mul,
        show f * (l + 1) * (2 * j) = 2 * j * f * (l + 1) by ring]
    rw [hterm]
    simpa only [UC.eulerTerm, weight, if_pos hq, f] using sample_geometric hx (weight m n q)
  · simp only [primeSample, weight, UC.eulerTerm, if_neg hq, zero_mul]
    exact hasSum_zero

theorem sample_sum {m n j : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hj : 1 ≤ j)
    {E : ℝ} (he : HasSum (UC.eulerTerm m n j) E) :
    HasSum (primeSample m n j) E := by
  have hnonneg : 0 ≤ primeSample m n j := by
    intro p
    exact mul_nonneg (weight_nonneg m n p.1)
      (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg (normPower m n p)) _))
  have hout : HasSum (fun q : ℕ => ∑' l : ℕ, primeSample m n j (q, l)) E := by
    have hfun : (fun q : ℕ => ∑' l : ℕ, primeSample m n j (q, l)) = UC.eulerTerm m n j :=
      funext fun q => (sample_local hm hn hj q).tsum_eq
    rw [hfun]
    exact he
  have hs : Summable (primeSample m n j) :=
    (summable_prod_of_nonneg hnonneg).mpr
      ⟨fun q => (sample_local hm hn hj q).summable, hout.summable⟩
  rw [← hs.tsum_prod.trans hout.tsum_eq]
  exact hs.hasSum

theorem sample_group {m n j : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hj : 1 ≤ j)
    {E : ℝ} (h : HasSum (primeSample m n j) E) :
    HasSum (UC.eulerTerm m n j) E :=
  h.prod_fiberwise (sample_local hm hn hj)

theorem prime_moment {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (k : ℕ) (p : ℕ × ℕ) :
    scale k * moment k (primeProfile m n p) = primeSample m n (k + 2) p := by
  rcases p with ⟨q, l⟩
  change scale k * moment k (fun t => weight m n q * ramp (normPower m n (q, l)) t) =
    weight m n q * (((normPower m n (q, l) : ℕ) : ℝ) ^ (2 * (k + 2)))⁻¹
  rw [moment_mul, mul_left_comm]
  by_cases hq : q.Prime
  · exact congrArg (fun x : ℝ => weight m n q * x)
      (ramp_moment k (hq.pos.trans_le (normPower_ge hm hn hq l)))
  · rw [weight, if_neg hq, zero_mul, zero_mul]

end FrontierPrime.AU
