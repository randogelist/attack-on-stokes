import CollatzDeltaOne.PrimeTransfer.Component.LayerBank

/-! Disjoint inverse layers force a lower bound along arbitrarily large
cutoffs in every component. No predecessor-density hypothesis is used. -/
noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Component
open Finset CollatzAP
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000

def members (n X : ℕ) := (Icc 1 X).filter (Meets n)
def capital (y : ℕ) (S : Finset ℕ) := ∑ m ∈ S, (y:ℝ) / m
def used (t y : ℕ) := (Icc 1 (2^t*y)).filter fun m => ∃ j < t, orbit j m = y

lemma disjoint_bank {y : ℕ} (hy : ¬Returns y) (t : ℕ) :
    Disjoint (used t y) (bank t y) := by
  apply disjoint_left.mpr
  intro m hm hn
  obtain ⟨_,j,hj,h⟩ := mem_filter.mp hm
  have he := (mem_filter.mp hn).2
  exact hy ⟨t-j,by omega,by conv => lhs; rw [← h, ← orbit_add, Nat.sub_add_cancel hj.le, he]⟩

lemma grow {y : ℕ} (hy : ¬ Returns y) (t : ℕ) :
    capital y (used t y) + capital y (bank t y) ≤ capital y (used (t+1) y) := by
  have sub : used t y ∪ bank t y ⊆ used (t+1) y := by
    intro m hm
    have le : 2^t*y ≤ 2^(t+1)*y :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    rcases mem_union.mp hm with h|h
    · obtain ⟨hr,j,hj,he⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl le hr,j,by omega,he⟩
    · obtain ⟨hr,he⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl le hr,t,by omega,he⟩
  unfold capital
  rw [← sum_union (disjoint_bank hy t)]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity

lemma inside {n y : ℕ} (hm : Meets n y) (t : ℕ) :
    capital y (used t y) ≤ capital y (members n (2^t*y)) := by
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro m h
  obtain ⟨hp,j,_,he⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hp,meets_trans hm (meets_symm ⟨j,0,he⟩)⟩

lemma double_upper {n X y : ℕ} (hx : 0 < X)
    (hs : 32*y*(members n (2*X)).card < 2*X) :
    capital y (members n (2*X)) ≤ capital y (members n X) + 1/16 := by
  let S := members n X
  let L := members n (2*X)
  have sub : S ⊆ L := by
    intro m h
    obtain ⟨hp,hm⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl (by omega) hp,hm⟩
  have bound : capital y (L \ S) ≤ 1/16 := by
    calc
      _ ≤ ∑ _m ∈ L \ S, (y:ℝ) / X := by
        apply sum_le_sum
        intro m hm
        obtain ⟨hl,hn⟩ := mem_sdiff.mp hm
        obtain ⟨hi,hj⟩ := mem_filter.mp hl
        have hle : X ≤ m := by
          by_contra! h
          exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,h.le⟩,hj⟩)
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
          (by exact_mod_cast hle)
      _ ≤ (L.card:ℝ)*((y:ℝ)/X) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          (card_le_card sdiff_subset)) (by positivity)
      _ ≤ 1/16 := by
        have h : (32:ℝ)*y*L.card < 2*X := by exact_mod_cast hs
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
  have eq : capital y (L \ S) + capital y S = capital y L := sum_sdiff sub
  change capital y L ≤ capital y S + 1/16
  linarith

theorem frequent {n y T : ℕ} (hy : 0 < y) (hm : Meets n y) (hr : ¬Returns y)
    (hb : ∀ t ≥ T, (1:ℝ)/8 ≤ capital y (bank t y)) (N : ℕ) :
    ∃ X ≥ N, 0 < X ∧ X ≤ 32*y*(members n X).card := by
  by_contra! h
  let U := T+N
  let A (t : ℕ) := capital y (members n (2^t*y))
  let B (t : ℕ) := capital y (used t y)
  have step (t : ℕ) (ht : U ≤ t) : A (t+1) ≤ A t + 1/16 := by
    have hv : t < 2^t*y := Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hy)
    have hx : 0 < 2^t*y := by omega
    have hn : N ≤ 2*(2^t*y) := by dsimp [U] at ht; omega
    dsimp [A]
    rw [pow_succ', mul_assoc]
    exact double_upper hx (h _ hn (by omega))
  have hs (i : ℕ) : (i:ℝ)/16 ≤ A U := by
    have h₁ : B U + (i:ℝ)/8 ≤ B (U+i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hh := grow hr (U+i)
        have bh := hb (U+i) (by dsimp [U]; omega)
        unfold B at ih ⊢
        rw [← Nat.add_assoc, Nat.cast_succ]
        linarith only [hh,bh,ih]
    have h₂ : A (U+i) ≤ A U + (i:ℝ)/16 := by
      clear h₁
      induction i with
      | zero => simp
      | succ i ih =>
        rw [← Nat.add_assoc, Nat.cast_succ]
        linarith only [ih,step (U+i) (by omega)]
    have hi : B (U+i) ≤ A (U+i) := inside hm _
    have h₀ : 0 ≤ B U := sum_nonneg fun _ _ => by positivity
    linarith only [h₁,h₂,hi,h₀]
  obtain ⟨i,hi⟩ := exists_nat_gt (16*A U)
  linarith only [hs i,hi]

#print axioms frequent
end CollatzDeltaOne.PrimeTransfer.Component
end
