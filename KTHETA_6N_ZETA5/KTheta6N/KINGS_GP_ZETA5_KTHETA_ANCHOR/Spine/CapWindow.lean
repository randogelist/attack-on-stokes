import Mathlib.Tactic.Choose
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Window
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Successor

/-! The quantitative window at the prescribed anchor three. -/
namespace KThetaAnchor.CapWindow
open Anchor Farey Filter Separation Successor
noncomputable section

def B (j : ℕ) : ℕ := 144 * 4^j

theorem cast_cap (j : ℕ) : (B j : ℤ) = cap j := by simp [B, cap]

theorem growth (j : ℕ) : j < B j := by
  induction j with
  | zero => norm_num [B]
  | succ j ih =>
    rw [show B (j+1) = B j * 4 by unfold B; rw [pow_succ]; ring]
    omega

variable {x : ℝ} {d : ℕ}

private theorem full_jump {n m : ℕ} (hg : GapAt x d n) (hm : n^d+n ≤ m)
    {A C : ℤ} (ha : (n : ℤ) = A) (hc : (m : ℤ) = C)
    (F : Pair A) (G : Pair C) (hf : F.Inside x) (hh : G.Inside x) :
    (T F G).Positive := by
  subst A
  subst C
  exact jump hg hm F G hf hh

/-- All indices, including the early ones, have inside Farey pairs.
The proof uses the gap at a later cap to rule out exact equality. -/
theorem inside (h : MultiplicativeGap x d) (i : ℕ) : ∃ F : Pair (cap i), F.Inside x := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let m := max N (B i)
  have he : B i ≤ m := le_max_right _ _
  have hm : 0 < m := (Nat.zero_le i).trans_lt ((growth i).trans_le he)
  obtain ⟨G,hg⟩ := exists_pair hm (hN m (le_max_left _ _))
  have hle : cap i ≤ (m : ℤ) := by
    rw [← cast_cap]
    exact_mod_cast he
  exact bracket_of_positive (cap_ge_one i) (score_positive_below G hg (cap_ge_one i) hle)

/-- Any k satisfying the integer inequality works, including the least
eligible k. A single positive jump at length one is not asserted. -/
def Windows (x : ℝ) (e : ℕ) : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → 1 + (B j)^e ≤ 4^k →
    ∃ i ≥ j, i + 2 ≤ j + k ∧ ∃ (F : Pair (cap i)) (G : Pair (cap (i+2))),
      F.Inside x ∧ G.Inside x ∧ (T F G).Positive

theorem windows {e : ℕ} (h : MultiplicativeGap x (e+1)) : Windows x e := by
  choose F hf using inside h
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  unfold Windows
  filter_upwards [eventually_ge_atTop N] with j hj
  intro k hk hsize
  have hc : (B j)^(e+1) + B j ≤ B (j+k) := by
    calc
      _ = B j * (1+(B j)^e) := by rw [pow_succ]; ring
      _ ≤ B j * 4^k := Nat.mul_le_mul_left _ hsize
      _ = B (j+k) := by unfold B; rw [pow_add]; ring
  have hp := full_jump (hN (B j) (hj.trans (growth j).le)) hc (cast_cap j)
    (cast_cap (j+k)) (F j) (F (j+k)) (hf j) (hf (j+k))
  obtain ⟨i,hi,hi',hit⟩ := Window.BX02_window F hf j k hk hp
  exact ⟨i,hi,hi',F i,F (i+2),hf i,hf (i+2),hit⟩

theorem BX02 (h : ∀ δ : ℝ, 0 < δ → δ < 3409/3750 → SpectralData x δ (1674/25)) :
    Windows x 440 := windows (e := 440) (bx02Interior h).2.1

theorem BX30 (h : SpectralData x (151/125) (5628/100)) :
    Windows x 278 := windows (e := 278) (bx30 h).2.1

end
end KThetaAnchor.CapWindow
