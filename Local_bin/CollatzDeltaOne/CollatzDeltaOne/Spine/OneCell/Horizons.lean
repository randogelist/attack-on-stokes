import CollatzDeltaOne.Spine.Witness

/-! Exact simultaneous witnesses and least horizons for a fixed denominator. -/
namespace CollatzDeltaOne.OneCell
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem witness_mono (X : ℕ) {u v : ℕ} (huv : u ≤ v) :
    witnessed X u ⊆ witnessed X v := by
  intro n hn
  obtain ⟨hx,k,hk,he⟩ := (mem_witnessed X u n).mp hn
  exact (mem_witnessed X v n).mpr ⟨hx,k,mem_range.mpr
    ((mem_range.mp hk).trans_le (Nat.succ_le_succ huv)),he⟩

theorem witnessed_subset_hits (X T : ℕ) : witnessed X T ⊆ Inverse.hits X := by
  intro n hn
  obtain ⟨hx,k,_,he⟩ := (mem_witnessed X T n).mp hn
  obtain ⟨hp,hu⟩ := mem_Icc.mp hx
  exact (mem_hits X n).mpr ⟨hu,hp,k,he⟩

/-- A time capturing every hit through Y also captures all shorter prefixes. -/
theorem exact_through (Y : ℕ) :
    ∃ T : ℕ, ∀ X : ℕ, X ≤ Y → witnessed X T = Inverse.hits X := by
  obtain ⟨T,hT⟩ := witnessed_eq Y
  refine ⟨T,?_⟩
  intro X hxy
  ext n
  constructor
  · intro hn
    exact witnessed_subset_hits X T hn
  · intro hn
    obtain ⟨hx,hh⟩ := (mem_hits X n).mp hn
    have hy : n ∈ witnessed Y T := by
      rw [hT]
      exact (mem_hits Y n).mpr ⟨hx.trans hxy,hh⟩
    exact (mem_witnessed X T n).mpr
      ⟨mem_Icc.mpr ⟨hh.1,hx⟩,((mem_witnessed Y T n).mp hy).2⟩

def CoversThrough (B X T : ℕ) : Prop :=
  ∀ n : ℕ, n ≤ X → n ≤ B * (witnessed n T).card

private theorem covers_later {B X u v : ℕ} (h : CoversThrough B X u)
    (huv : u ≤ v) : CoversThrough B X v := by
  intro n hn
  exact (h n hn).trans
    (Nat.mul_le_mul_left B (Finset.card_le_card (witness_mono n huv)))

/-- For a fixed B the earliest time meeting every prefix inequality through X
is nondecreasing in X. -/
theorem horizons_of_finite_prefix {B : ℕ}
    (h : ∀ X : ℕ, 0 < X → ∃ T : ℕ, X ≤ B * (witnessed X T).card) :
    ∃ H : ℕ → ℕ, Monotone H ∧ ∀ X T : ℕ, H X ≤ T ↔ CoversThrough B X T := by
  classical
  have common (X : ℕ) : ∃ T, CoversThrough B X T := by
    obtain ⟨T,hT⟩ := exact_through X
    refine ⟨T,?_⟩
    intro n hn
    rw [hT n hn]
    cases n with
    | zero => exact Nat.zero_le _
    | succ m =>
      obtain ⟨u,hu⟩ := h (m+1) (Nat.succ_pos m)
      exact hu.trans (Nat.mul_le_mul_left B
        (Finset.card_le_card (witnessed_subset_hits (m+1) u)))
  let H : ℕ → ℕ := fun X => Nat.find (common X)
  have sufficesAt (X : ℕ) : CoversThrough B X (H X) := Nat.find_spec (common X)
  have least (X T : ℕ) (ht : CoversThrough B X T) : H X ≤ T :=
    Nat.find_min' (common X) ht
  refine ⟨H,?_,?_⟩
  · intro X Y hxy
    exact least X (H Y) (fun n hn => sufficesAt Y n (hn.trans hxy))
  · intro X T
    exact ⟨fun hle => covers_later (sufficesAt X) hle,least X T⟩

end CollatzDeltaOne.OneCell
