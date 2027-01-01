-- Adapted from Rahil Banthia, copyright 2026, Apache-2.0.
-- Lean 4.33 extraction with local namespaces. See THIRD_PARTY/BitwiseAP.txt.
module

public import BitwiseAP.Coupling.Particles

/-! Square-root mass of a single particle under one step. -/
@[expose] public section

namespace BitwiseAP.Fuse

open Finset Real

theorem adv_v (a : ℝ) (p : Pt) (b : ℕ) :
    v (root a b) (adv b p) =
      ((3 : ℝ) ^ (lift p b % 2) * v a p + (lift p b % 2 : ℕ)) / 2 := by
  have hs : 2 * ((adv b p).2 : ℝ) =
      (3 : ℝ) ^ (lift p b % 2) * (lift p b : ℝ) + (lift p b % 2 : ℕ) := by
    exact_mod_cast adv_state p b
  have hl : (lift p b : ℝ) = (p.2 : ℝ) + 3 ^ p.1 * b := by
    simp [lift]
  rw [hl] at hs
  unfold v root
  rw [adv_level, pow_add]
  linear_combination hs / 2

private lemma even_bound {a : ℝ} {q : Pt} (hv : 0 ≤ v a q)
    {b : ℕ} (he : lift q b % 2 = 0) :
    sqrt (v (root a b) (adv b q)) ≤ 0.708 * sqrt (v a q) := by
  rw [adv_v, he, pow_zero, one_mul, Nat.cast_zero, add_zero]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, sq_sqrt hv]
  linarith

private lemma odd_bound {a : ℝ} {q : Pt} (hv : 0 ≤ v a q)
    {b : ℕ} (ho : lift q b % 2 = 1) :
    sqrt (v (root a b) (adv b q)) ≤ 1.225 * sqrt (v a q) + 1 := by
  rw [adv_v, ho, pow_one, Nat.cast_one]
  apply sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  nlinarith [sqrt_nonneg (v a q), sq_sqrt hv]

end BitwiseAP.Fuse
end
