import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Stability
import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Lag

/-! Derive the denominator control in BX14 for rational minimizers. -/
namespace KThetaAnchor.Lag
open Anchor
noncomputable section

theorem score_bound {B : ℤ} (hb : 1 ≤ B) (x : ℝ) : score B x ≤ 1 := by
  by_cases hh : 0 < score B x
  · obtain ⟨F, hi⟩ := bracket_of_positive hb hh
    rw [BX01_min F hi]
    have hgap : (B : ℝ) ≤ (F.b : ℝ) + F.d := by exact_mod_cast F.gap.le
    have hpos := (lt_min hi.1 hi.2).le
    have h₁ : (0 : ℝ) ≤ F.b := by exact_mod_cast ((show (0 : ℤ) ≤ 1 by decide).trans F.hb)
    have h₂ : (0 : ℝ) ≤ F.d := by exact_mod_cast ((show (0 : ℤ) ≤ 1 by decide).trans F.hd)
    linarith only [F.normalize x, mul_le_mul_of_nonneg_right hgap hpos,
      mul_le_mul_of_nonneg_left (min_le_right (F.left x) (F.right x)) h₁,
      mul_le_mul_of_nonneg_left (min_le_left (F.left x) (F.right x)) h₂]
  · exact (le_of_not_gt hh).trans zero_le_one

variable (s : Selection)

theorem true_error (x : ℝ) (j : ℕ) :
    score (cap j) x ≤ |err s x j| := by
  have hp : (0 : ℝ) < cap j := by exact_mod_cast (show 0 < cap j from cap_ge_one j)
  rw [err, abs_mul, abs_of_pos hp]
  exact Stability.error_bound _ _ (s.pos j) (s.fits j) x

theorem err_lipschitz (x y : ℝ) (j : ℕ) :
    |err s x j| ≤ |err s y j| + (cap j : ℝ)^2 * |x-y| := by
  have hb : (0 : ℝ) < cap j := by exact_mod_cast (show 0 < cap j from cap_ge_one j)
  have hc : (s.q j : ℝ) ≤ cap j := by exact_mod_cast s.fits j
  have he : err s x j = err s y j + (cap j : ℝ) * (s.q j : ℝ) * (x-y) := by
    unfold err
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul, abs_of_pos (mul_pos hb (posQ s j)), sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hb.le) (abs_nonneg _)

/-- A drop in the selected denominator cannot preserve the represented
fraction if the selected pairs are reduced. We only need this implication. -/
def DistinctOnDrop : Prop :=
  ∀ j, s.q (j+1) < s.q j → delta s j 1 ≠ 0

theorem no_drop {x : ℝ} (hd : DistinctOnDrop s) (j : ℕ)
    (hj : |err s x j| ≤ score (cap j) x + 1/10)
    (hn : |err s x (j+1)| ≤ 1 + 1/10) : s.q j ≤ s.q (j+1) := by
  by_contra hb
  have hdrop := lt_of_not_ge hb
  have hΔ : (1 : ℝ) ≤ |(delta s j 1 : ℝ)| := by
    have hp : 0 < |delta s j 1| := abs_pos.mpr (hd j hdrop)
    exact_mod_cast (show (1 : ℤ) ≤ |delta s j 1| from hp)
  have hc : (cap (j+1) : ℝ) = 4 * (cap j : ℝ) := by
    unfold cap
    push_cast
    rw [pow_succ]
    ring
  have hB : (0 : ℝ) < cap j := by exact_mod_cast (show 0 < cap j from cap_ge_one j)
  have hq : (s.q j : ℝ) ≤ cap j := by exact_mod_cast s.fits j
  have hq' : (s.q (j+1) : ℝ) ≤ cap j := by exact_mod_cast (hdrop.le.trans (s.fits j))
  have hsmall := Stability.error_bound (s.p (j+1)) _ (s.pos (j+1))
    (hdrop.le.trans (s.fits j)) x
  have hnext : |err s x (j+1)| =
      4 * ((cap j : ℝ)*|(s.q (j+1) : ℝ)*x-s.p (j+1)|) := by
    rw [err, hc, abs_mul, abs_of_pos (by positivity : 0 < 4 * (cap j : ℝ)), mul_assoc]
  have hbound : |err s x j| ≤ 3/8 := by linarith only [hsmall,hnext,hj,hn]
  have hdet : 4 * (cap j : ℝ) * (delta s j 1 : ℝ) =
      4 * (s.q (j+1) : ℝ) * err s x j - (s.q j : ℝ) * err s x (j+1) := by
    unfold delta err
    rw [hc]
    push_cast
    ring
  have hh := abs_sub (4 * (s.q (j+1) : ℝ) * err s x j) ((s.q j : ℝ) * err s x (j+1))
  have hjp := posQ s j
  have hnp := posQ s (j+1)
  rw [← hdet, abs_mul, abs_of_pos (by positivity : 0 < 4 * (cap j : ℝ)),
    abs_mul, abs_of_pos (by positivity : 0 < 4 * (s.q (j+1) : ℝ)),
    abs_mul, abs_of_pos hjp] at hh
  linarith only [hh,hq,hq',hB,mul_le_mul_of_nonneg_left hΔ hB.le,
    mul_le_mul_of_nonneg_left hbound hnp.le, mul_le_mul_of_nonneg_left hn hjp.le]

theorem accurate_of_best {x : ℝ} {r : ℕ → ℝ} (hr : Stability.Accurate x r)
    (hb : ∀ j, |err s (r j) j| = score (cap j) (r j)) (hd : DistinctOnDrop s) :
    Accurate s x := by
  intro ε he
  let η := min (ε/2) (1/20)
  have hp : 0 < η := lt_min (by positivity) (by norm_num)
  have hη : η ≤ ε/2 := min_le_left _ _
  have hη' : η ≤ 1/20 := min_le_right _ _
  obtain ⟨N, hN⟩ := hr η hp
  have hu (j : ℕ) (hj : N ≤ j) : |err s x j| ≤ score (cap j) x + 2*η := by
    have hs := (abs_le.mp (Stability.score_lipschitz (cap_ge_one j) x (r j))).1
    have hv := err_lipschitz s x (r j) j
    rw [hb] at hv
    linarith only [hs,hv,hN j hj]
  have step (j : ℕ) (hj : N ≤ j) : s.q j ≤ s.q (j+1) := by
    apply no_drop s (x := x) hd j
    · linarith only [hu j hj,hη']
    · linarith only [hu (j+1) (by omega), hη', score_bound (cap_ge_one (j+1)) x]
  refine ⟨N, ?_⟩
  intro j hj
  refine ⟨true_error s x j, by linarith only [hu j hj,hη],
    by linarith only [hu j hj,hη,score_bound (cap_ge_one j) x], ?_⟩
  intro l hl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (step (j+k) (by omega))

theorem fixed_lag_of_minimizers {x : ℝ} {r : ℕ → ℝ} (hr : Stability.Accurate x r)
    (hb : ∀ j, |err s (r j) j| = score (cap j) (r j)) (hd : DistinctOnDrop s) :
    H3 x ↔ Pass s :=
  BX14 s (accurate_of_best s hr hb hd)

end
end KThetaAnchor.Lag
