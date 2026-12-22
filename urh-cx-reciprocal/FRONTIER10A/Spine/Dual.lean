import FRONTIER10A.Spine.Receiver

/-! A dual obstruction is relative to the supplied dictionary.
No completeness of that dictionary is assumed here. -/
set_option autoImplicit false

namespace URHConditional.FRONTIER10A.C10

def pairing {m : ℕ} (y : Fin m → ℚ) (f : ℕ → ℚ) : ℚ :=
  ∑ i : Fin m, y i * f i.val

def DictionaryFit (c : Code) (m : ℕ) (D : Finset ℚ) : Prop :=
  ∃ xs : List Atom, Fit c m xs ∧ ∀ a ∈ xs, a.t ∈ D

def Separates (c : Code) (m : ℕ) (D : Finset ℚ) (y : Fin m → ℚ) : Prop :=
  (∀ t ∈ D, pairing y (profile t) ≤ 0) ∧
  2 / (m : ℚ)^3 * (∑ i : Fin m, |y i|) < pairing y (sample c m)

instance (c : Code) (m : ℕ) (D : Finset ℚ) (y : Fin m → ℚ) :
    Decidable (Separates c m D y) := by
  unfold Separates
  infer_instance

def dualCheck (c : Code) (m : ℕ) (D : Finset ℚ) (y : Fin m → ℚ) : Bool :=
  decide (Separates c m D y)

private theorem signal_nonpos {m : ℕ} {D : Finset ℚ} (y : Fin m → ℚ)
    (hc : ∀ t ∈ D, pairing y (profile t) ≤ 0)
    (xs : List Atom) (ha : ∀ a ∈ xs, admissible a) (hd : ∀ a ∈ xs, a.t ∈ D) :
    pairing y (signal xs) ≤ 0 := by
  induction xs with
  | nil => simp [pairing, signal]
  | cons a xs ih =>
    have step : pairing y (signal (a :: xs)) =
        a.w * pairing y (profile a.t) + pairing y (signal xs) := by
      unfold pairing
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp only [signal]
      ring
    rw [step]
    exact add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (ha a (by simp)).2.2 (hc a.t (hd a (by simp))))
      (ih (fun b hb => ha b (by simp [hb])) (fun b hb => hd b (by simp [hb])))

theorem dual_excludes_fit {c : Code} {m : ℕ} {D : Finset ℚ} {y : Fin m → ℚ}
    (h : Separates c m D y) : ¬ DictionaryFit c m D := by
  rintro ⟨xs, ⟨_, _, ha, he⟩, hd⟩
  have hn := signal_nonpos y h.1 xs ha hd
  have hb : pairing y (sample c m) - pairing y (signal xs) ≤
      2 / (m : ℚ)^3 * (∑ i : Fin m, |y i|) := by
    unfold pairing
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro i _
    rw [← mul_sub]
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul, mul_comm (2 / (m : ℚ)^3)]
    exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)
  apply (not_le_of_gt h.2)
  linarith only [hn, hb]

theorem dualCheck_sound {c : Code} {m : ℕ} {D : Finset ℚ} {y : Fin m → ℚ}
    (h : dualCheck c m D y = true) : ¬ DictionaryFit c m D := by
  have hs : Separates c m D y := by simpa [dualCheck] using h
  exact dual_excludes_fit hs

end URHConditional.FRONTIER10A.C10
