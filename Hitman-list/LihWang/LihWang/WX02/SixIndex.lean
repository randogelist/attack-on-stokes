import LihWang.WX02.FiveIndex
import LihWang.WX02.Spine.SmallSixProof

namespace LihWang.WX02

theorem smallIdentities : SmallReplay.Identities :=
  ⟨SmallReplay.Four.row, SmallReplay.Five.row, SmallReplay.Six.row⟩

theorem smallInputs : SmallInputs := SmallReplay.inputs smallIdentities

theorem small_order_margin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 4 ≤ n) (hu : n < 7) (hA : DS A) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    scale A * t * (1-t) / 1000000 ≤
      (1-t) * d n + t * A.permanent - line A t :=
  small_margin hA (SmallReplay.signs smallIdentities hn hu hA) ht ht'

theorem through_six {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) (hu : n ≤ 6) (hA : DS A) : HalfChord A := by
  by_cases h : 4 ≤ n
  · exact chord_of_small hA (SmallReplay.signs smallIdentities h (by omega) hA)
  · apply three_active hn hA
    obtain ⟨I,hI,he⟩ := support_order A
    exact Or.inl ⟨I, by omega, he⟩

theorem main_through_six {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) (hu : n ≤ 6) (hA : DS A) (α : ℝ) (hl : 1/2 ≤ α) (hr : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  public_of_halfChord (through_six A hn hu hA) α hl hr

#check smallInputs
#check small_order_margin
#check main_through_six

end LihWang.WX02
