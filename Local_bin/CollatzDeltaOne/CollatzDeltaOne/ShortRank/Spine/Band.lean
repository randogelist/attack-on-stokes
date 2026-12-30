import CollatzDeltaOne.ShortRank.Spine.Transfer

/-! A rank j counts odd departures. A depth t counts all departures.
In the rectangle J ≤ j < 16 J, J ≤ t < 128 J each inverse word
contributes to at most one row at a fixed depth. -/
namespace CollatzDeltaOne.ShortRank
open Finset CollatzAP
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000

def starts (y t : ℕ) : Finset ℕ :=
  (Icc 1 (y * 2 ^ t)).filter (fun n => orbit t n = y)

def piece (y j t : ℕ) : ℝ :=
  ∑ n ∈ starts y t, if Inverse.odds t n = j then Inverse.factor t n else 0

def band (y j : ℕ) : ℝ := ∑ t ∈ Ico j (8*j), piece y j t

theorem piece_nonneg (y j t : ℕ) : 0 ≤ piece y j t := by
  unfold piece
  apply sum_nonneg
  intro n _
  split
  · exact Inverse.factor_nonneg _ _
  · exact le_rfl

theorem column (y t : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, piece y j t ≤ Inverse.atNode t y := by
  change _ ≤ ∑ n ∈ starts y t, Inverse.factor t n
  unfold piece
  rw [sum_comm]
  refine sum_le_sum ?_
  intro n _
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact Inverse.factor_nonneg _ _

theorem rectangle (y J : ℕ) :
    ∑ j ∈ Ico J (16*J), band y j ≤
      ∑ t ∈ Ico J (128*J), Inverse.atNode t y := by
  calc
    _ ≤ ∑ j ∈ Ico J (16*J), ∑ t ∈ Ico J (128*J), piece y j t := by
      refine sum_le_sum fun j hj => ?_
      unfold band
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        rw [mem_Ico] at ht hj ⊢
        omega
      · exact fun t _ _ => piece_nonneg _ _ _
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun t _ => column y t _

theorem high_column (y J : ℕ) (hJ : 0 < J)
    (hb : ∀ j ≥ J, (9/1000 : ℝ) ≤ band y j) :
    ∃ t ≥ J, (1/1000 : ℝ) ≤ Inverse.atNode t y := by
  by_contra! h
  have ha : (∑ _j ∈ Ico J (16*J), (9/1000 : ℝ)) ≤
      ∑ _t ∈ Ico J (128*J), (1/1000 : ℝ) :=
    (sum_le_sum (s := Ico J (16*J)) (fun j hj => hb j (mem_Ico.mp hj).1)).trans
      ((rectangle y J).trans
        (sum_le_sum fun t ht => (h t (mem_Ico.mp ht).1).le))
  rw [sum_const, sum_const, Nat.card_Ico, Nat.card_Ico,
    show 16*J-J = 15*J by omega, show 128*J-J = 127*J by omega,
    nsmul_eq_mul, nsmul_eq_mul] at ha
  push_cast at ha
  linarith only [ha, (Nat.cast_pos.mpr hJ : (0 : ℝ) < J)]

theorem of_band {d y : ℕ} (hy : y ∈ Inverse.layer d) (hd : d ≤ Q*L)
    (hb : ∃ J : ℕ, ∀ j ≥ J, (9/1000 : ℝ) ≤ band y j) :
    CollatzDensity.COLLATZ_EXPLICIT_NATURAL_DENSITY := by
  obtain ⟨J,hJ⟩ := hb
  apply transfer hy hd
  intro N
  let m := max (N+1) J
  obtain ⟨t,ht,hu⟩ := high_column y m ((Nat.succ_pos N).trans_le (le_max_left _ _))
    (fun j hj => hJ j ((le_max_right _ _).trans hj))
  exact ⟨t, le_trans (Nat.le_succ N) ((le_max_left _ _).trans ht), hu⟩

end
end CollatzDeltaOne.ShortRank
