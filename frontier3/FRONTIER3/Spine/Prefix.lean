import FRONTIER3.Spine.Growth

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace FRONTIER3

/-! The finite observation is the list of increments through square index
2^N. One stricter comparison gives a whole interval of ordinary comparisons. -/

def CellMatch (X Y : ℕ → ℚ) (N : ℕ) : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 2^N → X m - X (m-1) = Y m - Y (m-1)

theorem coeff_of_cells {X Y : ℕ → ℚ} {N k : ℕ} (a : ℚ)
    (hxy : CellMatch X Y N) (hk : k ≤ N) : coeff X a k = coeff Y a k := by
  have hp : (2 : ℕ)^k ≤ 2^N := pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hk
  unfold coeff
  apply congrArg (fun z : ℚ => z - a * pole k)
  refine Finset.sum_congr rfl ?_
  intro m hm
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
  rw [hxy m hl (hu.trans hp)]

theorem energy_of_cells {X Y : ℕ → ℚ} {N n : ℕ} (a : ℚ)
    (hxy : CellMatch X Y N) (hn : n ≤ N) :
    energy (coeff X a) n = energy (coeff Y a) n := by
  unfold energy
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [coeff_of_cells a hxy ((Finset.mem_Icc.mp hk).2.trans hn)]

theorem square_cutoff {j N : ℕ} (hj : j ≤ 2^N) : j^2 ≤ 4^N := by
  calc
    j^2 ≤ ((2 : ℕ)^N)^2 := by
      simp only [pow_two]
      exact Nat.mul_le_mul hj hj
    _ = 4^N := by
      rw [← pow_mul (2 : ℕ) N 2, Nat.mul_comm N 2, pow_mul (2 : ℕ) 2 N,
        show (2 : ℕ)^2 = 4 by decide]

/-- Matching the squares d_p² suffices. The correction at 3 is common. -/
theorem cells_of_primes {d b : ℕ → ℤ} {N : ℕ}
    (hdb : ∀ p : ℕ, p.Prime → p ≤ 4^N → (d p : ℚ)^2 = (b p : ℚ)^2) :
    CellMatch (U d) (U b) N := by
  have hu (j : ℕ) (hj : j ≤ 2^N) : U d j = U b j := by
    unfold U T
    apply congrArg (fun z : ℚ => z + e j)
    refine Finset.sum_congr rfl ?_
    intro p hp
    obtain ⟨hr, hprime⟩ := Finset.mem_filter.mp hp
    apply hdb p hprime
    exact (Finset.mem_Icc.mp hr).2.trans (square_cutoff hj)
  intro m _ hm
  rw [hu m hm, hu (m-1) ((Nat.sub_le m 1).trans hm)]

theorem prefix_of_primes {d : ℕ → ℤ} {N : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ≤ 4^N → (d p : ℚ)^2 = (cubic p : ℚ)^2)
    (n : ℕ) (hn : n ≤ N) : energy (coeff (U d) 1) n = score n :=
  energy_of_cells 1 (cells_of_primes h) hn

theorem energy_mono (a : ℕ → ℚ) : Monotone (energy a) := by
  intro n m hnm
  unfold energy
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro k hk
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  exact Finset.mem_Icc.mpr ⟨hl,hu.trans hnm⟩

theorem Hn_nonneg (n : ℕ) : 0 ≤ Hn n := by
  unfold Hn
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem Hn_mono : Monotone Hn := by
  intro n m hnm
  unfold Hn
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro i hi
  exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hnm)

theorem budget_mono {l n : ℕ} (h : l ≤ n) :
    (l : ℚ) * Hn l ≤ (n : ℚ) * Hn n :=
  mul_le_mul (by exact_mod_cast h) (Hn_mono h) (Hn_nonneg _) (Nat.cast_nonneg _)

/-- The right endpoint is charged to the left endpoint's smaller budget. -/
def checkPrefix (A : ℕ → ℚ) (l N : ℕ) : Bool :=
  decide (1 ≤ l ∧ l ≤ N ∧ A N ≤ (l : ℚ) * Hn l)

theorem checkPrefix_iff (A : ℕ → ℚ) (l N : ℕ) :
    checkPrefix A l N = true ↔ 1 ≤ l ∧ l ≤ N ∧ A N ≤ (l : ℚ) * Hn l := by
  simp [checkPrefix]

theorem through_of_check {A : ℕ → ℚ} {l N : ℕ}
    (hmono : Monotone A) (h : checkPrefix A l N = true) :
    ∀ n : ℕ, l ≤ n → n ≤ N → A n ≤ (n : ℚ) * Hn n := by
  intro n hl hn
  have hc := ((checkPrefix_iff A l N).mp h).2.2
  exact (hmono hn).trans (hc.trans (budget_mono hl))

theorem prefix_of_checked_cells {X : ℕ → ℚ} {l N : ℕ}
    (hxy : CellMatch X (U cubic) N)
    (h : checkPrefix (energy (coeff X 1)) l N = true) :
    ∀ n : ℕ, l ≤ n → n ≤ N → score n ≤ (n : ℚ) * Hn n := by
  intro n hl hn
  have he : energy (coeff X 1) n = score n := energy_of_cells 1 hxy hn
  rw [← he]
  exact through_of_check (energy_mono _) h n hl hn

/-- This conclusion concerns an unbounded sequence of certified intervals. -/
def BlockSupply (A : ℕ → ℚ) : Prop :=
  ∀ M : ℕ, ∃ l : ℕ, M ≤ l ∧ checkPrefix A l (2*l) = true

theorem late_of_blocks {A : ℕ → ℚ} (h : BlockSupply A) : Late A := by
  intro M
  obtain ⟨l,hM,hc⟩ := h M
  obtain ⟨hl,h2,hb⟩ := (checkPrefix_iff A l (2*l)).mp hc
  exact ⟨2*l,hM.trans h2,hl.trans h2,hb.trans (budget_mono h2)⟩

theorem blocks_of_linear {A : ℕ → ℚ} (h : LinearBound A) : BlockSupply A := by
  obtain ⟨C,hC⟩ := h
  intro M
  let t := 4*C+M
  let l : ℕ := 2^t
  have hlt : t < l := index_lt_pow t
  have hl : 1 ≤ l := by omega
  have hM : M ≤ t := by dsimp [t]; omega
  have h2 : l ≤ 2*l := by omega
  have hc : 2 * (C : ℚ) ≤ Hn l := by
    refine le_trans ?_ (Hn_dyadic t)
    dsimp [t]
    push_cast
    linarith [Nat.cast_nonneg (α := ℚ) M]
  refine ⟨l,hM.trans hlt.le,(checkPrefix_iff A l (2*l)).mpr ⟨hl,h2,?_⟩⟩
  calc
    A (2*l) ≤ ((2*l : ℕ) : ℚ) * C := hC _ (hl.trans h2)
    _ = (l : ℚ) * (2 * C) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)

theorem blocks_iff_late {A : ℕ → ℚ} (gap : LinearBound A ∨ Escape A) :
    BlockSupply A ↔ Late A := by
  refine ⟨late_of_blocks, ?_⟩
  intro h
  rcases gap with good | bad
  · exact blocks_of_linear good
  · exact (not_late_of_escape bad h).elim

end FRONTIER3
end
