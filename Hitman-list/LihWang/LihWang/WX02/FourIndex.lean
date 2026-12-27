import LihWang.WX02.Spine.SmallFourProof

namespace LihWang.WX02
namespace SmallReplay

theorem four_signs {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : DS A) :
    SmallSigns A := by
  have he (z : ℕ) (hz : z < 3) : 0 ≤ fourControl (coeff A) z := by
    have hc (k : ℕ) (hk : k ≤ 4) : coeff A k = diag 4 (orbit A) k :=
      orbit_coeff (by decide) A hk
    have h := (Four.row _ (laws_orbit (by decide) hA) z hz).nonneg hA (by omega)
    unfold fourControl at h ⊢
    rw [hc 2 (by decide), hc 3 (by decide), hc 4 (by decide)]
    exact h
  refine Or.inl ⟨rfl, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_zero] using he 0 (by decide)
  · simpa only [Nat.cast_one] using he 1 (by decide)
  · simpa only [Nat.cast_ofNat] using he 2 (by decide)

end SmallReplay

theorem order_four {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : DS A) : HalfChord A :=
  chord_of_small hA (SmallReplay.four_signs hA)

theorem main_through_four {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) (hu : n ≤ 4) (hA : DS A) (α : ℝ) (hl : 1/2 ≤ α) (hr : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent := by
  refine public_of_halfChord ?_ α hl hr
  rcases hu.eq_or_lt with he | h
  · subst n
    exact order_four hA
  · apply three_active hn hA
    obtain ⟨I,hI,he⟩ := support_order A
    exact Or.inl ⟨I, by omega, he⟩

#check order_four
#check main_through_four

end LihWang.WX02
