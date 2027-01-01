/- Adapted from Level.Descent.Coupling.Mass by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Particles

/-!
# Square-root mass under a simultaneous step

The two lifts have opposite parities at every particle.  We estimate
their weighted contribution before merging equal images.  Merging
can only decrease either sum.
-/

@[expose] public section

namespace Fuse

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

theorem valid_push {A : SetP} {a : ℝ} (h : Valid A a) (b : ℕ) :
    Valid (push A b) (root a b) := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
  rw [adv_v]
  have hv := h p hp
  positivity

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

private lemma mass_image (A : SetP) (a : ℝ) (b : ℕ) :
    mass (push A b) (root a b) ≤ ∑ q ∈ A, sqrt (v (root a b) (adv b q)) := by
  unfold mass push
  induction A using Finset.induction_on with
  | empty => simp
  | @insert q A hq ih =>
    rw [image_insert, sum_insert hq]
    by_cases hd : adv b q ∈ A.image (adv b)
    · rw [insert_eq_of_mem hd]
      exact ih.trans (le_add_of_nonneg_left (sqrt_nonneg _))
    · rw [sum_insert hd]
      exact add_le_add le_rfl ih

theorem mass_step {A : SetP} {a : ℝ} (h : Valid A a) (b : ℕ) :
    mass (push A b) (root a b) ≤ 2 * mass A a + A.card := by
  calc
    _ ≤ ∑ q ∈ A, sqrt (v (root a b) (adv b q)) := mass_image A a b
    _ ≤ ∑ q ∈ A, (2 * sqrt (v a q) + 1) := by
      refine sum_le_sum fun q hq => ?_
      have hs := sqrt_nonneg (v a q)
      have he : lift q b % 2 = 0 ∨ lift q b % 2 = 1 := by omega
      rcases he with he | ho
      · linarith only [hs, even_bound (h q hq) he]
      · linarith only [hs, odd_bound (h q hq) ho]
    _ = _ := by simp [mass, sum_add_distrib, mul_sum]

/-- Either parity can incur the coefficient 1.225.  Its excess over
the even coefficient is 0.517, paid at the probability of that parity. -/
private lemma mass_weighted {A : SetP} {a : ℝ} (h : Valid A a) {p c : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ 1 - p)
    (hc₀ : 0.708 + 0.517 * p ≤ c) (hc₁ : 0.708 + 0.517 * (1 - p) ≤ c) :
    p * mass (push A 0) (root a 0) + (1 - p) * mass (push A 1) (root a 1)
      ≤ c * mass A a + A.card := by
  calc
    _ ≤ p * (∑ q ∈ A, sqrt (v (root a 0) (adv 0 q))) +
        (1 - p) * (∑ q ∈ A, sqrt (v (root a 1) (adv 1 q))) :=
      add_le_add (mul_le_mul_of_nonneg_left (mass_image A a 0) hp)
        (mul_le_mul_of_nonneg_left (mass_image A a 1) hq)
    _ ≤ ∑ q ∈ A, (c * sqrt (v a q) + 1) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun q hmem => ?_
      have hv := h q hmem
      have hs := sqrt_nonneg (v a q)
      have hpar := adv_complement q
      have cases' : (lift q 0 % 2 = 0 ∧ lift q 1 % 2 = 1) ∨
          (lift q 0 % 2 = 1 ∧ lift q 1 % 2 = 0) := by omega
      rcases cases' with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · refine (add_le_add (mul_le_mul_of_nonneg_left (even_bound hv h₀) hp)
          (mul_le_mul_of_nonneg_left (odd_bound hv h₁) hq)).trans ?_
        linarith only [hp, mul_le_mul_of_nonneg_right hc₁ hs]
      · refine (add_le_add (mul_le_mul_of_nonneg_left (odd_bound hv h₀) hp)
          (mul_le_mul_of_nonneg_left (even_bound hv h₁) hq)).trans ?_
        linarith only [hq, mul_le_mul_of_nonneg_right hc₀ hs]
    _ = _ := by simp [mass, sum_add_distrib, mul_sum]

theorem mass_mean {A : SetP} {a : ℝ} (h : Valid A a) {p : ℝ}
    (hp : 0.45 ≤ p) (hq : p ≤ 0.55) :
    p * mass (push A 0) (root a 0) + (1-p) * mass (push A 1) (root a 1)
      ≤ 0.995 * mass A a + A.card := by
  apply mass_weighted h <;> linarith

theorem mass_fair {A : SetP} {a : ℝ} (h : Valid A a) :
    (mass (push A 0) (root a 0) + mass (push A 1) (root a 1)) / 2
      ≤ 0.967 * mass A a + A.card := by
  have hh := mass_weighted (p := 1/2) (c := 0.967) h
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  linarith only [hh]

end Fuse

end
