/- Adapted from Level.Descent.Coupling.Gap by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Curvature
import all FrozenDescent.Coupling.ShortPair

/-!
# The cost of a change of count gap

While the counts differ their order cannot reverse in a single step.
A hold has a one-unit mean credit loss. On a move, the curvature
pays the two new credits in advance.
-/

@[expose] public section
namespace Fuse.Couple
open Linear Steering

lemma gap_step (p q : Pt) (b : ℕ) :
    gap (adv b p) (adv b q) ≤ gap p q + 1 ∧ gap p q ≤ gap (adv b p) (adv b q) + 1 := by
  unfold gap Nat.dist
  rw [adv_level,adv_level]
  omega

lemma gap_swap (p q : Pt) : gap p q = gap q p := by
  unfold gap Nat.dist
  omega

lemma score_swap (M : ℕ) (f : ℕ → ℝ) (p q : Pt) : score M f p q = score M f q p := by
  have h : clock p q = clock q p := by
    by_cases he : p.1 = q.1
    · have hg : gap p q = 0 := by unfold gap Nat.dist; omega
      rw [clock_zero hg,clock_zero ((gap_swap _ _).trans hg)]
    unfold clock
    rw [gap_swap p q]
    split <;> split <;> first | rfl | omega
  rw [score,score,h,gap_swap p q]

lemma score_bounds (M : ℕ) (f : ℕ → ℝ) (p q : Pt) :
    f (gap p q) ≤ score M f p q ∧
    score M f p q ≤ f (gap p q) + price M (gap p q) * fee (gap p q) := by
  have hh := price_nonneg M (gap p q)
  unfold score
  exact ⟨le_add_of_nonneg_right (by positivity),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast clock_le p q) hh)⟩

private theorem down_ordered {M : ℕ} {f : ℕ → ℝ} (hf : Curve M f)
    {p q : Pt} (h : p.1 < q.1) (hM : gap p q < M) :
    score M f (adv 0 p) (adv 0 q) + score M f (adv 1 p) (adv 1 q) +
      2*price M (gap p q) ≤ 2*score M f p q := by
  let j := gap p q
  have hj : q.1 = p.1+j := by unfold j gap Nat.dist; omega
  have hjp : 0 < j := by omega
  have hpp := adv_complement p
  have hqq := adv_complement q
  by_cases hc : lift p 0 % 2 = lift q 0 % 2
  · have hl : (adv 0 p).1 ≤ (adv 0 q).1 := by rw [adv_level,adv_level]; omega
    have hr : (adv 1 p).1 ≤ (adv 1 q).1 := by rw [adv_level,adv_level]; omega
    have hz : gap (adv 0 p) (adv 0 q) = gap p q := by
      unfold gap Nat.dist
      rw [adv_level,adv_level]
      omega
    have ho : gap (adv 1 p) (adv 1 q) = gap p q := by
      unfold gap Nat.dist
      rw [adv_level,adv_level]
      omega
    have he : clock (adv 0 p) (adv 0 q) + clock (adv 1 p) (adv 1 q) + 2 =
        2 * clock p q := by
      simp only [clock,ite_eq_left hl,ite_eq_left hr,ite_eq_left h.le,hz,ho]
      exact Linear.credits holding hjp hj hc
    have he' : (clock (adv 0 p) (adv 0 q) : ℝ) + clock (adv 1 p) (adv 1 q) + 2 =
        2 * (clock p q:ℝ) := by exact_mod_cast he
    unfold score
    rw [hz,ho]
    linarith only [congrArg (fun x : ℝ => price M (gap p q) * x) he']
  · have ha := (score_bounds M f (adv 0 p) (adv 0 q)).2
    have hb := (score_bounds M f (adv 1 p) (adv 1 q)).2
    have hd := hf.down j hjp hM
    have hu := (score_bounds M f p q).1
    have hm : (gap (adv 0 p) (adv 0 q) = j-1 ∧ gap (adv 1 p) (adv 1 q) = j+1) ∨
        (gap (adv 1 p) (adv 1 q) = j-1 ∧ gap (adv 0 p) (adv 0 q) = j+1) := by
      unfold gap Nat.dist
      simp only [adv_level]
      omega
    change _ + 2 * price M j ≤ _
    change f j ≤ _ at hu
    rcases hm with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rw [h1] at ha
      rw [h2] at hb
      linarith only [ha,hb,hd,hu]
    · rw [h2] at ha
      rw [h1] at hb
      linarith only [ha,hb,hd,hu]

theorem score_down {M : ℕ} {f : ℕ → ℝ} (hf : Curve M f)
    {p q : Pt} (hg : 0 < gap p q) (hM : gap p q < M) :
    score M f (adv 0 p) (adv 0 q) + score M f (adv 1 p) (adv 1 q) +
      2*price M (gap p q) ≤ 2*score M f p q := by
  rcases lt_trichotomy p.1 q.1 with h|h|h
  · exact down_ordered hf h hM
  · unfold gap Nat.dist at hg
    omega
  · rw [score_swap _ _ p q,score_swap _ _ (adv 0 p),score_swap _ _ (adv 1 p),gap_swap p q]
    exact down_ordered hf h (by rwa [gap_swap])

theorem score_small {M : ℕ} (hm : 0 < M) {f : ℕ → ℝ} (hf : Curve M f)
    {p q : Pt} (h : gap p q = 0) (b : ℕ) :
    score M f (adv b p) (adv b q) ≤ (2:ℝ)^24*M := by
  let j := gap (adv b p) (adv b q)
  have hj : j ≤ 1 := by have := (gap_step p q b).1; unfold j; omega
  have hc : (j:ℝ) ≤ 1 := by exact_mod_cast hj
  have hs := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) M)
  refine (score_bounds _ _ _ _).2.trans ?_
  change f j + price M j * fee j ≤ _
  linarith only [price_bound hm j,hf.up j,hs,Nat.cast_nonneg (α := ℝ) M]

end Fuse.Couple
end
