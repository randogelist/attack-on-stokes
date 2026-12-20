import FRONTIER_PRIME.Spine.Chebotarev
import FRONTIER_PRIME.SplitWeights.Loss
import FRONTIER_PRIME.SplitWeights.Modulus
import FRONTIER_PRIME.TripleWeights.Scale

/-! Sufficient single-modulus distribution hypothesis. The same center is
required for every admissible n at a fixed X and m. The power inequality
is exactly the bound B X^(3/5) n, with all exponents made integral. -/

noncomputable section
namespace FrontierPrime
open SW
set_option autoImplicit false

def SplitModulusEstimate : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ m : ℕ, eligible X m → ∃ Y : ℝ, Y ≤ B * splitScale X m ∧
      ∀ n : ℕ, 1 ≤ n → n^10 ≤ X → Squarefree n → Nat.Coprime n m →
        |progressionCount X m n - Y * (n.totient : ℝ)⁻¹|^5 ≤
          B^5 * (X : ℝ)^3 * (n : ℝ)^5

/-- The arithmetic estimate supplies every pair at every admissible level.
No dependence on J is introduced into the center Y. -/
theorem uniform_of_split_modulus (h : SplitModulusEstimate) : UniformSplitCount := by
  obtain ⟨B,hB,N,hn⟩ := h
  obtain ⟨M,hs⟩ := TW.scales
  have hc : 0 < loss := lt_of_lt_of_le zero_lt_one loss_ge_one
  refine ⟨B * loss, mul_pos hB hc, max N M, ?_⟩
  intro X hx m hm
  obtain ⟨K,hK,hsize,hL,hlog,_⟩ := hs X ((le_max_right _ _).trans hx)
  obtain ⟨Y,hy,herr⟩ := hn X ((le_max_left _ _).trans hx) m hm
  have hL0 : 0 < Real.log (X : ℝ) := by linarith
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hm.1)
  have hk3 : 1 ≤ K^3 := one_le_pow₀ hK
  have hX : 1 ≤ X := (show 1 ≤ (K^3)^20 from one_le_pow₀ hk3).trans hsize
  rw [← pow_mul] at hsize
  have hkx : K^50 ≤ X :=
    (pow_le_pow_right₀ hK (by decide : (50 : ℕ) ≤ 3 * 20)).trans hsize
  refine ⟨Y,hy.trans ?_,?_⟩
  · have hscale : 0 ≤ splitScale X m := by unfold splitScale; positivity
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le loss_ge_one) hscale
  intro J _ hj d e hd he
  obtain ⟨h1,h10,hsq,hcop⟩ := good_lcm hm.1 hj hd he
  have hpair := herr (Nat.lcm d e) h1 h10 hsq hcop
  have hJ' : (J : ℝ)^20 ≤ (X : ℝ) := by exact_mod_cast hj
  have h10' : (Nat.lcm d e : ℝ)^10 ≤ (X : ℝ) := by exact_mod_cast h10
  have hK' : (K : ℝ)^50 ≤ (X : ℝ) := by exact_mod_cast hkx
  have hml := multiplier_loss hm hX hL hlog
  have hfinal := absorb_error (Nat.cast_nonneg X) hB (Nat.cast_nonneg J)
    (Nat.cast_nonneg K)
    (abs_nonneg (progressionCount X m (Nat.lcm d e) - Y * ((Nat.lcm d e).totient : ℝ)⁻¹))
    (mul_nonneg hm0.le (sq_nonneg (Real.log (X : ℝ)))) hJ' h10' hK' hpair hml
  unfold splitDensity unitCost
  rw [div_div, mul_comm (Real.log (X : ℝ)^2) (m : ℝ), ← mul_div_assoc]
  exact (le_div_iff₀ (mul_pos hm0 (pow_pos hL0 2))).mpr hfinal

/-- The remaining implication is a separate input, with no sieve parameters. -/
theorem effective_of_split_modulus (h : KummerLaw → SplitModulusEstimate) :
    EffectiveSplitting :=
  fun hk => uniform_of_split_modulus (h hk)

end FrontierPrime
end
