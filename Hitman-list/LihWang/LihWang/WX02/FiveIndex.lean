import LihWang.WX02.FourIndex
import LihWang.WX02.Spine.SmallFiveProof

namespace LihWang.WX02
namespace SmallReplay

theorem five_signs {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : DS A) :
    SmallSigns A := by
  have he (z : ℕ) (hz : z < 4) : 0 ≤ fiveControl (coeff A) z := by
    have hc (k : ℕ) (hk : k ≤ 5) : coeff A k = diag 5 (orbit A) k :=
      orbit_coeff (by decide) A hk
    have h := (Five.row _ (laws_orbit (by decide) hA) z hz).nonneg hA (by omega)
    unfold fiveControl at h ⊢
    rw [hc 2 (by decide), hc 3 (by decide), hc 4 (by decide), hc 5 (by decide)]
    exact h
  refine Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩)
  · simpa only [Nat.cast_zero] using he 0 (by decide)
  · simpa only [Nat.cast_one] using he 1 (by decide)
  · simpa only [Nat.cast_ofNat] using he 2 (by decide)
  · simpa only [Nat.cast_ofNat] using he 3 (by decide)

theorem inputs_of_six
    (hs : ∀ L : SixReplay.WordValues, Laws 6 L → ∀ z : ℕ, z < 5 →
      Row 6 L (7+z) (orderSixControl (diag 6 L) z)) : SmallInputs :=
  inputs ⟨Four.row, Five.row, hs⟩

end SmallReplay

theorem order_five {A : Matrix (Fin 5) (Fin 5) ℝ} (hA : DS A) : HalfChord A :=
  chord_of_small hA (SmallReplay.five_signs hA)

theorem main_through_five {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) (hu : n ≤ 5) (hA : DS A) (α : ℝ) (hl : 1/2 ≤ α) (hr : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent := by
  rcases hu.eq_or_lt with he | h
  · subst n
    exact public_of_halfChord (order_five hA) α hl hr
  · exact main_through_four A hn (by omega) hA α hl hr

#check order_five
#check SmallReplay.inputs_of_six
#check main_through_five

end LihWang.WX02
