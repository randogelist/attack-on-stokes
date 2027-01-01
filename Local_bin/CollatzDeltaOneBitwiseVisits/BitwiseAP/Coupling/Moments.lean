-- Adapted from Rahil Banthia, copyright 2026, Apache-2.0.
-- Lean 4.33 extraction with local namespaces. See THIRD_PARTY/BitwiseAP.txt.
-- Local change for Lean 4.33. Use signed differences and depend only on FairPair and Mass.
module

public import BitwiseAP.Coupling.FairPair
import all BitwiseAP.Coupling.Mass

/-!
# Two moment estimates under fair bits

The squared count gap has mean increment at most one. The square-root
offsets contract even with a small discount depending on the gap.
-/

@[expose] public section
namespace BitwiseAP.Fuse.Couple
open Real

lemma adv_nn {x : ℝ} {p : Pt} (hp : 0 ≤ v x p) (b : ℕ) :
    0 ≤ v (root x b) (adv b p) := by
  rw [adv_v]
  positivity

private lemma mean_one {x : ℝ} {p : Pt} (hp : 0 ≤ v x p) :
    sqrt (v (root x 0) (adv 0 p)) + sqrt (v (root x 1) (adv 1 p)) ≤
      1.934 * sqrt (v x p) + 2 := by
  have h := adv_complement p
  by_cases he : lift p 0 % 2 = 0
  · linarith only [BitwiseAP.Fuse.even_bound hp he,BitwiseAP.Fuse.odd_bound hp (by omega : lift p 1 % 2 = 1),
      sqrt_nonneg (v x p)]
  · linarith only [BitwiseAP.Fuse.odd_bound hp (by omega : lift p 0 % 2 = 1),
      BitwiseAP.Fuse.even_bound hp (by omega : lift p 1 % 2 = 0),sqrt_nonneg (v x p)]

lemma mean_size {x : ℝ} {p q : Pt} (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) :
    size (root x 0) (adv 0 p) (adv 0 q) + size (root x 1) (adv 1 p) (adv 1 q) ≤
      1.934 * size x p q + 4 := by
  unfold size
  linarith only [mean_one hp,mean_one hq]

private lemma disc_step (p q : Pt) (b : ℕ) :
    0.99 * disc (gap (adv b p) (adv b q)) ≤ disc (gap p q) := by
  have h := (gap_step p q b).2
  rw [mul_comm,← disc_succ]
  exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 0.99) (by norm_num) h

noncomputable def extra (M : ℕ) (x : ℝ) (p q : Pt) := M * disc (gap p q) * size x p q

lemma extra_step (M : ℕ) {x : ℝ} {p q : Pt} (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) :
    extra M (root x 0) (adv 0 p) (adv 0 q) + extra M (root x 1) (adv 1 p) (adv 1 q) ≤
      2*extra M x p q + 2*((M:ℝ) * disc (gap p q))*(3-0.02*size x p q) := by
  have hb (b : ℕ) := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (disc_step p q b)
      (size_nonneg (root x b) (adv b p) (adv b q))) (Nat.cast_nonneg (α := ℝ) M)
  have hd := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (disc_pos (gap p q)).le
  have hh := mul_le_mul_of_nonneg_left (mean_size hp hq) hd
  unfold extra
  linarith only [hb 0,hb 1,hh,hd,mul_nonneg hd (size_nonneg x p q)]

-- Squaring removes the orientation of the distance. The two bits
-- perturb the signed difference by opposite amounts, so the mixed
-- terms cancel and the remaining squared perturbation is at most one.
private lemma gap_sq (p q : Pt) :
    (gap p q : ℝ)^2 = ((p.1 : ℝ) - q.1)^2 := by
  unfold gap Nat.dist
  rcases le_total p.1 q.1 with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

lemma mean_gap_square (p q : Pt) :
    (gap (adv 0 p) (adv 0 q):ℝ)^2 + (gap (adv 1 p) (adv 1 q):ℝ)^2 ≤
      2*((gap p q:ℝ)^2+1) := by
  have comp (r : Pt) : ((lift r 1 % 2 : ℕ) : ℝ) = 1 - ((lift r 0 % 2 : ℕ) : ℝ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast (Nat.add_comm _ _).trans (adv_complement r)
  have he : (((lift p 0 % 2 : ℕ) : ℝ) - ((lift q 0 % 2 : ℕ) : ℝ))^2 ≤ 1 := by
    rcases Nat.mod_two_eq_zero_or_one (lift p 0) with hp | hp <;>
      rcases Nat.mod_two_eq_zero_or_one (lift q 0) with hq | hq <;> norm_num [hp, hq]
  rw [gap_sq, gap_sq, gap_sq]
  simp only [adv_level, Nat.cast_add, comp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (((p.1 : ℝ) - q.1)^2)) he) (by norm_num : (0 : ℝ) ≤ 2))
  exact le_of_eq (by ring)

end BitwiseAP.Fuse.Couple
end
