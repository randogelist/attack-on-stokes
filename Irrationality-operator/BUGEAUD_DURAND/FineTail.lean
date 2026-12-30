import BUGEAUD_DURAND.CoarseCollision

/-! Geometric summation of the fine collision tail. The only arithmetic
input to the resulting fine-tail estimate is the terminal occupancy
lower bound; it is not asserted here. -/
namespace BugeaudDurand.FineTail

open scoped BigOperators
open BugeaudDurand.Prefix BugeaudDurand.CoarseCollision BugeaudDurand.WeightedFlow

noncomputable section

theorem BD_geom_sum_cap (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, r^i) ≤ 1/(1-r) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact div_nonneg (by norm_num) (by linarith)
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero,pow_succ,← Finset.sum_mul]
    calc
      _ ≤ (1/(1-r))*r+1 := by
        exact add_le_add (mul_le_mul_of_nonneg_right ih hr) le_rfl
      _ = _ := by
        field_simp [show 1-r ≠ 0 by linarith]
        <;> ring

/-- Exact reverse-depth factorization by a contractive geometric ratio. -/
theorem BD_weight_reverse {h k m : ℕ} (hh : h ≤ k) (hk : k ≤ m) (u : ℝ) :
    weight h k u = weight h m u * ((3:ℝ)^(-u))^(m-k) := by
  have heN : m-h = (k-h)+(m-k) := by omega
  have heR : ((m-h:ℕ):ℝ) = ((k-h:ℕ):ℝ)+((m-k:ℕ):ℝ) := by exact_mod_cast heN
  unfold weight
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ)≤3),
    ← Real.rpow_add (by norm_num : (0:ℝ)<3)]
  congr 1
  rw [heR]
  ring

theorem BD_weighted_tail_geometric {h b m : ℕ} (hh : h ≤ b) (hb : b ≤ m)
    (u : ℝ) (hu : 0 < u) :
    (∑ k ∈ Finset.Icc b m, weight h k u) ≤
      weight h m u / (1-(3:ℝ)^(-u)) := by
  classical
  let r : ℝ := (3:ℝ)^(-u)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr' : r < 1 := by
    change (3:ℝ)^(-u) < 1
    rw [← Real.rpow_zero (3:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hinj : ∀ a ∈ Finset.Icc b m, ∀ a' ∈ Finset.Icc b m,
      m-a = m-a' → a=a' := by
    intro a ha a' ha' he
    have ha1 := (Finset.mem_Icc.mp ha).2
    have ha2 := (Finset.mem_Icc.mp ha').2
    omega
  have himg : (Finset.Icc b m).image (fun k => m-k) ⊆ Finset.range (m-b+1) := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    have h := Finset.mem_Icc.mp hk
    exact Finset.mem_range.mpr (by omega)
  have hsum : (∑ k ∈ Finset.Icc b m, r^(m-k)) ≤ 1/(1-r) := by
    calc
      _ = ∑ l ∈ (Finset.Icc b m).image (fun k => m-k), r^l :=
        (Finset.sum_image hinj).symm
      _ ≤ ∑ l ∈ Finset.range (m-b+1), r^l :=
        Finset.sum_le_sum_of_subset_of_nonneg himg (fun i _ _ => pow_nonneg hr i)
      _ ≤ _ := BD_geom_sum_cap r hr hr' _
  calc
    _ = ∑ k ∈ Finset.Icc b m, weight h m u*r^(m-k) := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hl,hu'⟩ := Finset.mem_Icc.mp hk
      exact BD_weight_reverse (hh.trans hl) hu' u
    _ = weight h m u*(∑ k ∈ Finset.Icc b m, r^(m-k)) := by rw [Finset.mul_sum]
    _ ≤ weight h m u*(1/(1-r)) :=
      mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (by norm_num) _)
    _ = _ := by dsimp [r]; ring

/-- Fine tail controlled by terminal occupancy alone, with an explicit
constant independent of parent depth and terminal depth. This is a
conditional estimate on actual arithmetic counts, not a proof of B3. -/
theorem BD_fine_tail_of_terminal_occupancy {h b m Q c : ℕ}
    (hh : h ≤ b) (hb : b ≤ m) (w : Word h) (u K₀ : ℝ)
    (hu : 0 < u) (hQ : 0 < Q) (hscale : 8*(c+1)*Q^2 < 3^b)
    (hOcc : weight h m u ≤ K₀*(prefixMass (hh.trans hb) (hitMultiplicity Q c) w:ℝ)) :
    (∑ k ∈ Finset.Icc b m, weight h k u *
        (collisionAt (m := m) (hitMultiplicity Q c) w k : ℝ)) ≤
      (((2*c+2:ℕ):ℝ)*K₀/(1-(3:ℝ)^(-u))) *
        (prefixMass (hh.trans hb) (hitMultiplicity Q c) w : ℝ)^2 := by
  let H : ℝ := (prefixMass (hh.trans hb) (hitMultiplicity Q c) w : ℝ)
  let A : ℝ := ((2*c+2:ℕ):ℝ)
  let D : ℝ := 1-(3:ℝ)^(-u)
  have hH : 0 ≤ H := Nat.cast_nonneg _
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hD : 0 < D := by
    dsimp [D]
    have he : (3:ℝ)^(-u) < 1 := by
      rw [← Real.rpow_zero (3:ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    linarith
  calc
    _ ≤ A*H*(∑ k ∈ Finset.Icc b m, weight h k u) :=
      BD_weighted_fine_tail hh hb w u hQ hscale
    _ ≤ A*H*(weight h m u/D) :=
      mul_le_mul_of_nonneg_left (BD_weighted_tail_geometric hh hb u hu) (mul_nonneg hA hH)
    _ ≤ A*H*((K₀*H)/D) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hOcc hD.le) (mul_nonneg hA hH)
    _ = _ := by dsimp [A,H,D]; ring

#print axioms BD_geom_sum_cap
#print axioms BD_weight_reverse
#print axioms BD_weighted_tail_geometric
#print axioms BD_fine_tail_of_terminal_occupancy

end
end BugeaudDurand.FineTail
