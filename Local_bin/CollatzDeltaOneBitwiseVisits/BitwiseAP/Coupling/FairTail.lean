-- Adapted from Rahil Banthia, copyright 2026, Apache-2.0.
-- Lean 4.33 extraction with local namespaces. See THIRD_PARTY/BitwiseAP.txt.
-- Local change for Lean 4.33. Join the score and moment estimates here.
module

public import BitwiseAP.Coupling.Gap
public import BitwiseAP.Coupling.Moments
public import BitwiseAP.Coupling.BinaryPeriod

/-!
# An explicit fair coupling bound

At a small tie there is a successful word, although most words can
fail. The sum of the next few survival probabilities accounts for
this success at the present step.
-/

@[expose] public section
namespace BitwiseAP.Fuse.Couple
open Finset Linear

private lemma attempt {p q : Pt} {x : ℝ} (hp : 0 ≤ v x p) (hq : 0 ≤ v x q)
    (hz : gap p q = 0) (hu : size x p q ≤ 2^40) :
    1 ≤ 2^trial * (1-survive trial p q) := by
  have he : p.1 = q.1 := by unfold gap Nat.dist at hz; omega
  have hh {z : ℝ} (h : 0 ≤ z) (h' : Real.sqrt z ≤ 2^40) : z ≤ 2^(2*40) := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
    rw [Real.sq_sqrt h,←pow_mul] at hsq
    exact hsq
  have h1 : v x p ≤ 2^(2*40) := hh hp (by
    unfold size at hu; linarith only [hu,Real.sqrt_nonneg (v x q)])
  have h2 : v x q ≤ 2^(2*40) := hh hq (by
    unfold size at hu; linarith only [hu,Real.sqrt_nonneg (v x p)])
  have hpair : PairBound := short_pairs holding fee_sum
  obtain ⟨r,hr,hm⟩ := hpair (by decide : 0 < 40) (by rw [he]) hp h1 hq h2
  exact survive_drop hr hm

private lemma bonus {p q : Pt} (M : ℕ) (hd : p ≠ q) :
    2^(trial+26) * (M:ℝ) * future (adv 0 p) (adv 0 q) +
    2^(trial+26) * (M:ℝ) * future (adv 1 p) (adv 1 q) +
    2^27 * (M:ℝ) * (2^trial * (1-survive trial p q)) =
    2 * (2^(trial+26) * (M:ℝ) * future p q) := by
  rw [pow_add (2:ℝ) trial 26]
  linarith only [congrArg (fun z : ℝ => 2^trial * 2^26 * (M:ℝ) * z) (future_step hd)]

lemma cost_ge {M : ℕ} {f : ℕ → ℝ} (hf : Curve M f) (x : ℝ) (p q : Pt) :
    (M:ℝ)*gap p q ≤ cost M f x p q := by
  have h := (hf.low _).trans (score_bounds M f p q).1
  have hd := disc_pos (gap p q)
  have hs := size_nonneg x p q
  have hb := future_nonneg p q
  unfold cost
  have h1 : 0 ≤ (M:ℝ) * disc (gap p q) * size x p q := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hd.le) hs
  have h2 : 0 ≤ 2^(trial+26) * (M:ℝ) * future p q :=
    mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _)) hb
  exact (h.trans (le_add_of_nonneg_right h1)).trans (le_add_of_nonneg_right h2)

lemma cost_step {M : ℕ} (hM : 0 < M) {f : ℕ → ℝ} (hf : Curve M f)
    {x : ℝ} {p q : Pt} (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) (hd : p ≠ q) (hg : gap p q < M) :
    cost M f (root x 0) (adv 0 p) (adv 0 q) + cost M f (root x 1) (adv 1 p) (adv 1 q)
      + 2 ≤ 2 * cost M f x p q := by
  have he := extra_step M hp hq
  unfold extra at he
  have hb := bonus M hd
  have hn := mul_nonneg (show 0 ≤ 2^27 * (M:ℝ) by positivity)
    (mul_nonneg (show (0:ℝ) ≤ 2^trial by positivity) (sub_nonneg.mpr (survive_le trial p q)))
  unfold cost
  by_cases hz : gap p q = 0
  · have ha := score_small hM hf hz 0
    have ha' := score_small hM hf hz 1
    have hM' : 1 ≤ (M:ℝ) := by exact_mod_cast hM
    have hs : 0 ≤ score M f p q := (show 0 ≤ (M:ℝ)*gap p q by positivity).trans
      ((hf.low _).trans (score_bounds M f p q).1)
    have h0 : disc (gap p q) = 1 := by simp [hz,disc]
    rw [h0] at he ⊢
    by_cases hu : size x p q ≤ 2^40
    · have hlarge := mul_le_mul_of_nonneg_left (attempt hp hq hz hu)
        (by positivity : 0 ≤ 2^27 * (M:ℝ))
      have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (size_nonneg x p q)
      linarith only [ha,ha',he,hs,hb,hlarge,hM',hpos]
    · have hlarge := mul_le_mul_of_nonneg_left (not_le.mp hu).le (Nat.cast_nonneg (α := ℝ) M)
      linarith only [ha,ha',he,hs,hb,hn,hM',hlarge]
  · have hs := score_down hf (Nat.pos_of_ne_zero hz) hg
    have hpos := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (disc_pos (gap p q)).le
    unfold price at hs
    linarith only [he,hb,hn,hs,hpos,mul_nonneg hpos (size_nonneg x p q)]

private lemma cost_stop {M : ℕ} (hm : 0 < M) {f : ℕ → ℝ} (hf : Curve M f)
    (n : ℕ) (hn : n ≤ M^2)
    {x : ℝ} {p q : Pt} (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) :
    (n:ℝ)*survive n p q ≤ cost M f x p q := by
  induction n generalizing p q x with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact le_trans (by positivity) (cost_ge hf x p q)
  | succ n ih =>
    by_cases hd : p = q
    · subst q
      rw [survive_same,mul_zero]
      exact le_trans (by positivity) (cost_ge hf x p p)
    by_cases hg : gap p q < M
    · have h1 := ih (by omega) (adv_nn hp 0) (adv_nn hq 0)
      have h2 := ih (by omega) (adv_nn hp 1) (adv_nn hq 1)
      have he := congrArg (fun z : ℝ => (n:ℝ) * z) (survive_step n p q)
      rw [Nat.cast_succ]
      linarith only [cost_step hm hf hp hq hd hg,h1,h2,he,survive_le (n+1) p q]
    · have hn' : (n+1:ℕ) ≤ M*gap p q :=
        hn.trans (by rw [sq]; exact Nat.mul_le_mul_left M (le_of_not_gt hg))
      have hc : (↑(n+1):ℝ) ≤ (M:ℝ)*gap p q := by exact_mod_cast hn'
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (survive_le (n+1) p q)).trans
        (hc.trans (cost_ge hf _ _ _))

theorem cost_up {M : ℕ} (hm : 0 < M) {f : ℕ → ℝ} (hf : Curve M f) (x : ℝ) (p q : Pt) :
    cost M f x p q ≤ 2^5200 * (M:ℝ)*(1+gap p q+size x p q) := by
  have hs := (score_bounds M f p q).2
  have hfut := mul_le_mul_of_nonneg_left (future_le p q)
    (by positivity : 0 ≤ 2^(trial+26)*(M:ℝ))
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (disc_le (gap p q)) (Nat.cast_nonneg (α := ℝ) M))
    (size_nonneg x p q)
  have hp := price_bound hm (gap p q)
  have hu := hf.up (gap p q)
  have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (size_nonneg x p q)
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Nat.cast_nonneg (α := ℝ) (gap p q))
  have hv : (trial:ℝ) ≤ 2^16 := by norm_num [trial]
  have hb : (2:ℝ)^(trial+26)*trial ≤ 2^5199 := by
    calc
      _ ≤ 2^(trial+26) * 2^16 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 2^(trial+26+16) := (pow_add _ _ _).symm
      _ ≤ 2^5199 := pow_le_pow_right₀ (by norm_num) (by decide)
  have ha : (2:ℝ)^27 ≤ 2^5199 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hlow : (M:ℝ) ≤ M * (1+(gap p q:ℝ)+size x p q) := by
    linarith only [h₁,h₂]
  have hN : 0 ≤ (M:ℝ) * (1+(gap p q:ℝ)+size x p q) := (Nat.cast_nonneg M).trans hlow
  have hbase : score M f p q + (M:ℝ) * disc (gap p q) * size x p q ≤
      2^27 * (M * (1+(gap p q:ℝ)+size x p q)) := by
    linarith only [hs,hd,hp,hu,h₁,h₂,Nat.cast_nonneg (α := ℝ) M]
  unfold cost
  apply le_trans (add_le_add hbase hfut)
  calc
    _ = 2^27 * (M * (1+(gap p q:ℝ)+size x p q)) + 2^(trial+26) * (trial:ℝ) * M := by rw [mul_right_comm (2^(trial+26):ℝ)]
    _ ≤ 2^5199 * (M * (1+(gap p q:ℝ)+size x p q)) + 2^5199 * (M * (1+(gap p q:ℝ)+size x p q)) :=
        add_le_add (mul_le_mul_of_nonneg_right ha hN) (mul_le_mul hb hlow (Nat.cast_nonneg _) (by positivity))
    _ = _ := by
      rw [← add_mul,← two_mul,← pow_succ',← mul_assoc]

/-- The probability of still being separate after M² bits is O((1+gap+size)/M). -/
theorem fair_tail {M : ℕ} (hm : 0 < M) {x : ℝ} {p q : Pt}
    (hp : 0 ≤ v x p) (hq : 0 ≤ v x q) :
    (M:ℝ)*survive (M^2) p q ≤ 2^5200 * (1+gap p q+size x p q) := by
  obtain ⟨f,hf⟩ := curve_exists M hm
  have h := (cost_stop hm hf (M^2) le_rfl hp hq).trans (cost_up hm hf _ _ _)
  rw [Nat.cast_pow,sq,mul_assoc] at h
  apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by positivity)
  linarith only [h]

end BitwiseAP.Fuse.Couple
end
