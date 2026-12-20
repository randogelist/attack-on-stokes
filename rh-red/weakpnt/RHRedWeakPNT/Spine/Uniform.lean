import RHRedWeakPNT.Spine.Fixed
import RHRedWeakPNT.Spine.Projection
import RHRedWeakPNT.Spine.Saving
import RHRedWeakPNT.Spine.Window

/-! The cutoff for the fixed base can be entirely ineffective. The
power-saving estimate is only on the difference between levels. -/

namespace RHRedWeakPNT
open Filter

/-- After summing at most (log x)^A characters we retain B powers of log x. -/
theorem level_comparison (M A B : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, 2 ≤ k →
      ((M ^ k : ℕ) : ℝ) ≤ Real.log x ^ A →
      ∀ a : ℕ, a.Coprime M → a < M ^ k →
        |((M ^ k).totient : ℝ) * psiAP (M ^ k) a x -
          ((M ^ 2).totient : ℝ) * psiAP (M ^ 2) (a % (M ^ 2)) x| ≤
          x / Real.log x ^ B := by
  filter_upwards [twisted_saving A (A + B), eventually_gt_atTop (1 : ℝ)]
    with x hχ hx k hk hq a ha ha'
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have he : 0 ≤ x / Real.log x ^ (A + B) := by positivity
  refine (comparison M hM k hk x a ha ha' _ he
    (fun χ h => hχ (M ^ k) χ hq h)).trans ?_
  refine (mul_le_mul_of_nonneg_right hq he).trans_eq ?_
  rw [pow_add]
  field_simp <;> ring

private theorem residue_coprime {a M : ℕ} (h : a.Coprime M) :
    (a % (M ^ 2)).Coprime (M ^ 2) := by
  have hh : a.Coprime (M ^ 2) := (Nat.coprime_pow_right_iff (by decide : 0 < 2) a M).mpr h
  change Nat.gcd (a % (M ^ 2)) (M ^ 2) = 1
  rw [← Nat.gcd_rec]
  exact hh.symm

/-- The uniform weak prime number theorem for every reduced residue in
the tower. No uniformity in M is asserted. -/
theorem uniform_WeakPNT_AP (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    UniformAP psiAP M A := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [fixed_level (M ^ 2) (ε / 2) hhalf, level_comparison M A 1 hM,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 / (ε / 2))),
    eventually_gt_atTop (1 : ℝ)] with x hbase hc hl hx k hk hq a ha ha'
  have hb := hbase (a % (M ^ 2)) (residue_coprime ha) (Nat.mod_lt _ (NeZero.pos _))
  have hd := hc k hk hq a ha ha'
  rw [pow_one] at hd
  have hsmall : x / Real.log x ≤ ε / 2 * x := by
    have hu := (div_le_iff₀ hhalf).mp hl
    rw [div_le_iff₀ (Real.log_pos hx)]
    calc
      x ≤ x * (Real.log x * (ε / 2)) :=
        le_mul_of_one_le_right (zero_lt_one.trans hx).le hu
      _ = _ := by ring
  obtain ⟨hl₁, hu₁⟩ := abs_le.mp (hd.trans hsmall)
  obtain ⟨hl₂, hu₂⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem uniform_theta_AP (M A : ℕ) [NeZero M] (hM : 4 ∣ M) : UniformAP thetaAP M A :=
  uniformTheta (uniform_WeakPNT_AP M A hM)

/-- Shorter interval than the one required for the data construction. -/
theorem dyadic_window (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ A →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + Real.log 2 :=
  exists_prime_dyadic M A hM (uniform_theta_AP M A hM)

/-- Statement of the original supplier, including its coercions and endpoints. -/
theorem prime_window (M A : ℕ) [NeZero M] (hM : 4 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k > 1, M ^ k ≤ W ^ A → ∀ U ∈ Set.Icc W (W ^ A),
      ∃ p, p.Prime ∧ p ≡ 1 [MOD M ^ k] ∧ Real.log p ∈ Set.Icc U (U + W) := by
  simpa only [Nat.cast_pow] using
    RHRedWeakPNT.exists_prime_modEq_one_log_mem M A hM (uniform_theta_AP M A hM)

end RHRedWeakPNT
