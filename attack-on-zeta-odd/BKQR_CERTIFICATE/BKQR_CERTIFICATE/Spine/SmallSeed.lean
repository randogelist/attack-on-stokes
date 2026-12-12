import BKQR_CERTIFICATE.Spine.Pairs

/-! No primality or enumeration for unselected integers is needed. -/

namespace BKQ.Certificate
noncomputable section

theorem column_loss (s : Order) (hc : TenCheck s) (q : ℕ) :
    525 * scale s 16 * grid 16 ≤
      256 * (∑ p ∈ window 16, intWeight s 16 p * gap s 16 p q) := by
  let f := fun p => intWeight s 16 p * gap s 16 p q
  have pair (i : Fin 5) : 105 * scale s 16 * grid 16 ≤
      256 * (f (leftP i) + f (rightP i)) := by
    have d := (hc i).2.2.trans (Nat.mul_le_mul_left 16
      (gap_triangle s 16 (leftP i) (rightP i) q))
    have hx := Nat.mul_le_mul_right (gap s 16 (leftP i) q)
      (weight_lower s (members hc i).1)
    have hy := Nat.mul_le_mul_right (gap s 16 (rightP i) q)
      (weight_lower s (members hc i).2)
    have hz := Nat.mul_le_mul_left (15 * scale s 16) d
    dsimp [f]
    linarith only [hx,hy,hz]
  calc
    _ = ∑ _i : Fin 5, 105 * scale s 16 * grid 16 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    _ ≤ ∑ i : Fin 5, 256 * (f (leftP i) + f (rightP i)) :=
      Finset.sum_le_sum fun i _ => pair i
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (five_pair_sum hc f)

theorem loss_lower (s : Order) (hc : TenCheck s) :
    525 * baseMass s 16 ≤ 67108864 * loss s 16 := by
  have hl : 525 * scale s 16 * grid 16 * mass16 s ≤ 256 * loss s 16 := by
    unfold mass16 loss
    rw [Finset.sum_comm]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    have h := Nat.mul_le_mul_right (intWeight s 16 q) (column_loss s hc q)
    refine h.trans (le_of_eq ?_)
    rw [Nat.mul_assoc, Finset.sum_mul]
    apply congrArg (fun x : ℕ => 256 * x)
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hm := Nat.mul_le_mul_right (525 * grid 16 * mass16 s) (mass_bounds s hc).2
  change 525 * (grid 16 * mass16 s ^ 2) ≤ 67108864 * loss s 16
  linarith only [hl,hm]

theorem err_budget (s : Order) (hc : TenCheck s) :
    33554432 * (2 * (3 * errDen s 16 + errCoeff s * grid 16)) ≤
      13 * (errDen s 16 * grid 16) := by
  have hw : (window 16).Nonempty := ⟨leftP 0, (members hc 0).1⟩
  have hmin : firstPrime 16 ∈ window 16 := by
    unfold firstPrime
    rw [dif_pos hw]
    exact Finset.min'_mem _ _
  have hbig := (selected hmin).2.2.2
  have hk : 100000 ≤ firstPrime 16 :=
    le_trans (show 100000 ≤ Nat.factorial 16 by decide) hbig.le
  have hu : 1000000000 ≤ errDen s 16 := by
    cases s with
    | five =>
        exact le_trans (show 1000000000 ≤ 24 * 100000 ^ 2 by decide)
          (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left hk 2))
    | seven =>
        exact le_trans (show 1000000000 ≤ 6 * 100000 ^ 3 by decide)
          (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hk 3))
  have hc' : errCoeff s ≤ 11 := by cases s <;> decide
  rw [show grid 16 = 72057594037927936 by decide]
  omega

private theorem numeric_seed (D S V E : ℕ) (hd : 0 < D) (hv : 0 < V)
    (lossBound : 525 * D ≤ 67108864 * S)
    (errBound : 33554432 * E ≤ 13 * V) :
    rounded 16 ((D - 2 * S) * V + D * E, D * V) < 65536 := by
  have a : 33554432 * (D - 2 * S) ≤ 33553907 * D := by omega
  have b : 65536 * ((D - 2 * S) * V + D * E) ≤ 65535 * (D * V) := by
    have h₁ := Nat.mul_le_mul_right V a
    have h₂ := Nat.mul_le_mul_left D errBound
    linarith only [h₁,h₂]
  have hp := Nat.mul_pos hd hv
  unfold rounded
  change (if D * V ≤ (D - 2 * S) * V + D * E then 2 ^ 16 else
      (2 ^ 16 * ((D - 2 * S) * V + D * E) + D * V - 1) / (D * V)) < 65536
  rw [if_neg (by omega : ¬ D * V ≤ (D - 2 * S) * V + D * E)]
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [show (2 : ℕ) ^ 16 = 65536 by decide]
  omega

theorem dyadic_seed_of_ten (s : Order) (hc : TenCheck s) : h s 16 < 65536 := by
  have hg : 0 < grid 16 := by decide
  have hd : 0 < baseMass s 16 :=
    Nat.mul_pos hg (pow_pos (mass_bounds s hc).1 _)
  have he := err_budget s hc
  have hepos : 0 < 33554432 * (2 * (3 * errDen s 16 + errCoeff s * grid 16)) := by
    have : 0 < errCoeff s := by cases s <;> decide
    positivity
  have hv : 0 < errDen s 16 * grid 16 := by omega
  unfold h
  have hdata : rowData s 16 =
      ((baseMass s 16 - 2 * loss s 16) * (errDen s 16 * grid 16) +
        baseMass s 16 * (2 * (3 * errDen s 16 + errCoeff s * grid 16)),
       baseMass s 16 * (errDen s 16 * grid 16)) := by
    simp only [rowData, Nat.mul_assoc]
  rw [hdata]
  exact numeric_seed _ _ _ _ hd hv (loss_lower s hc) he

end
end BKQ.Certificate
